import WUP.PauliTomography.UniformPauliInput
import WUP.PauliTomography.UniformAssignments
import WUP.Foundations.BitCost

/-! A fixed expression per commutation matrix entry. Neither addresses nor expression
trees depend on the Pauli digits. The parity accumulator occurs only once at each step. -/
namespace WUP.PauliTomography
open WUP.Foundations

private def sympDigitExpr (x y : ℕ) : NatExpr :=
  .mul (.mul (.le (.const 1) (.load x)) (.le (.const 1) (.load y)))
    (.eq (.eq (.load x) (.load y)) (.const 0))

private def parityStep (acc z : NatExpr) : NatExpr :=
  .eq (.eq acc z) (.const 0)

private def sympExpr : (n : ℕ) → (Fin n → ℕ) → (Fin n → ℕ) → NatExpr
  | 0, _, _ => .const 0
  | n+1, A, B => parityStep
      (sympExpr n (fun i => A i.castSucc) (fun i => B i.castSucc))
      (sympDigitExpr (A (Fin.last n)) (B (Fin.last n)))

private lemma sympExpr_size (n : ℕ) (A B : Fin n → ℕ) :
    (sympExpr n A B).size ≤ 20*n+1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h := ih (fun i => A i.castSucc) (fun i => B i.castSucc)
    simp only [sympExpr, parityStep, sympDigitExpr, NatExpr.size]
    omega

private lemma sympDigit_spec {x y : ℕ} {m : ℕ → ℕ} {p q : Pauli1}
    (hx : m x = pauliDigit p) (hy : m y = pauliDigit q) :
    (sympDigitExpr x y).eval m = (pauli1SympBit p q).val.toNat ∧
    (sympDigitExpr x y).peak m ≤ 4 := by
  simp only [sympDigitExpr, NatExpr.peak, NatExpr.eval, hx, hy]
  cases p <;> cases q <;> decide

private lemma parityStep_spec {a b : NatExpr} {m : ℕ → ℕ} {p q : Bool}
    (ha : a.eval m = p.toNat ∧ a.peak m ≤ 4)
    (hb : b.eval m = q.toNat ∧ b.peak m ≤ 4) :
    (parityStep a b).eval m = (xor p q).toNat ∧ (parityStep a b).peak m ≤ 4 := by
  simp only [parityStep, NatExpr.peak, NatExpr.eval, ha.1, hb.1]
  constructor
  · cases p <;> cases q <;> decide
  · have := ha.2
    have := hb.2
    split_ifs <;> omega

private lemma sympExpr_spec (n : ℕ) (A B : Fin n → ℕ) (P Q : PauliString n)
    (m : ℕ → ℕ) (N : ℕ) (hA : ∀ i, A i < N) (hB : ∀ i, B i < N)
    (hp : ∀ i, m (A i) = pauliDigit (P i)) (hq : ∀ i, m (B i) = pauliDigit (Q i)) :
    (sympExpr n A B).span ≤ N ∧
    (sympExpr n A B).eval m = (pauliStrSympBit n P Q).val.toNat ∧
    (sympExpr n A B).peak m ≤ 4 := by
  induction n with
  | zero => exact ⟨Nat.zero_le _, rfl, by simp [sympExpr, NatExpr.peak]⟩
  | succ n ih =>
    obtain ⟨h,hs⟩ := ih (fun i => A i.castSucc) (fun i => B i.castSucc)
      (fun i => P i.castSucc) (fun i => Q i.castSucc)
      (fun i => hA _) (fun i => hB _) (fun i => hp _) (fun i => hq _)
    constructor
    · have := hA (Fin.last n)
      have := hB (Fin.last n)
      simp only [sympExpr, parityStep, sympDigitExpr, NatExpr.span]
      omega
    · exact parityStep_spec hs (sympDigit_spec (hp (Fin.last n)) (hq (Fin.last n)))

private def rowAddr {M : ℕ} (n base : ℕ) (i : Fin M) (j : Fin n) :=
  base + (i.val * n + j.val)

private def entryExpr (n M base : ℕ) (k : Fin (M*M)) :=
  let ij : Fin M × Fin M := finProdFinEquiv.symm k
  sympExpr n (rowAddr n base ij.1) (rowAddr n base ij.2)

def commMatrixProg (n M base out : ℕ) : NatProgram :=
  NatProgram.writes (List.finRange (M*M)) (fun k => out+k.val) (entryExpr n M base)

theorem commMatrixProg_cost (n M base out : ℕ) :
    NatProgram.cost (commMatrixProg n M base out) ≤ M*M*(20*n+2) := by
  simpa only [commMatrixProg, List.length_finRange] using
    NatProgram.writes_cost (List.finRange (M*M)) (fun k => out+k.val)
      (entryExpr n M base) (K := 20*n+2)
      (fun _ => Nat.add_le_add_right (sympExpr_size n _ _) 1)

theorem commMatrixProg_spec {n M base out N H : ℕ} {P : Fin M → PauliString n} {m : ℕ → ℕ}
    (hp : pauliMemSpec P base m) (hb : base+M*n ≤ out) (ho : out+M*M ≤ N) (hh : 4 ≤ H) :
    let p := commMatrixProg n M base out
    NatProgram.Fits N H p m ∧ (∀ k, k < out → NatProgram.run p m k = m k) ∧
    ∀ i j : Fin M, NatProgram.run p m (out + (i.val*M+j.val)) =
      ((bitBuildCommMat n M P).val i j).toNat := by
  let v := fun k : Fin (M*M) =>
    let ij : Fin M × Fin M := finProdFinEquiv.symm k
    ((bitBuildCommMat n M P).val ij.1 ij.2).toNat
  have ha (i : Fin M) (j : Fin n) : rowAddr n base i j < out := by
    have h := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at h
    unfold rowAddr
    omega
  have he (k : Fin (M*M)) (s : ℕ → ℕ) (hs : ∀ j < out, s j = m j) :
      (entryExpr n M base k).eval s = v k ∧
      (entryExpr n M base k).peak s ≤ H ∧ (entryExpr n M base k).span ≤ N := by
    let ij : Fin M × Fin M := finProdFinEquiv.symm k
    have hN (i : Fin M) (j : Fin n) : rowAddr n base i j < N :=
      (ha i j).trans_le (by omega)
    have hm (i : Fin M) (j : Fin n) : s (rowAddr n base i j) = pauliDigit (P i j) :=
      (hs _ (ha i j)).trans (hp i j)
    obtain ⟨hsp,hev,hpk⟩ := sympExpr_spec n _ _ (P ij.1) (P ij.2) s N
      (hN ij.1) (hN ij.2) (hm ij.1) (hm ij.2)
    refine ⟨?_, hpk.trans hh, hsp⟩
    simp only [v, bitBuildCommMat, BitComp.mapFin_val]
    exact hev
  obtain ⟨hf,hu,hv⟩ := NatProgram.writes_spec (List.finRange (M*M)) (fun k => out+k.val)
    (entryExpr n M base) v (List.nodup_finRange _)
    (fun _ _ h => Fin.ext (Nat.add_left_cancel h)) (fun k => by omega) he
  refine ⟨hf, fun k hk => hu k (fun i _ => by omega), ?_⟩
  intro i j
  have h := hv (finProdFinEquiv (i,j)) (by simp)
  have heq : (finProdFinEquiv (i,j)).val = i.val*M+j.val := by
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  simp only [v, Equiv.symm_apply_apply, heq] at h
  exact h

end WUP.PauliTomography
