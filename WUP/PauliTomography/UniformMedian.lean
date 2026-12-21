import WUP.PauliTomography.StructuralOutputRows
import WUP.PauliTomography.UniformNatCompiler
import WUP.PauliTomography.MainCore

/-! # Median aggregation from the integer rows of repeated estimates -/
namespace WUP.PauliTomography.UniformMedian
open WUP.Foundations WUP.InfoGain

variable {M k D : ℕ}

def width (k M D : ℕ) := (2*k+1)*M + (2*k+1) + 2*D + 1

def matrix (D : ℕ) (rows : Fin (2*k+1) → Fin M → ℕ) :
    SRamState 8 ((2*k+1)*M) (width k M D) :=
  sramInitState _ _ _ fun j =>
    let rc := finProdFinEquiv.symm j
    sramWrap _ (min (rows rc.1 rc.2) (2*D))

theorem matrix_word (D : ℕ) (rows : Fin (2*k+1) → Fin M → ℕ)
    (r : Fin (2*k+1)) (i : Fin M) :
    ((matrix D rows).readMemNat (r.val*M+i.val)).val = min (rows r i) (2*D) := by
  let j := finProdFinEquiv (r,i)
  have hN : 0 < (2*k+1)*M := Nat.zero_lt_of_lt j.isLt
  have h : (min (rows r i) (2*D)) < 2^(width k M D) :=
    Nat.lt_of_le_of_lt (by unfold width; omega) Nat.lt_two_pow_self
  have hj : r.val*M+i.val = j.val := by simp [j,finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  rw [hj]
  simp only [matrix,sramInitState,SRamState.readMemNat,dite_eq_left hN,
    Nat.mod_eq_of_lt j.isLt, Fin.eta]
  change (sramWrap (width k M D)
    (min (rows (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) (2*D))).val = _
  rw [show finProdFinEquiv.symm j = (r,i) from Equiv.symm_apply_apply _ _]
  exact sramWrap_val_of_lt h

def machine (k M D : ℕ) : SRamProg 8 ((2*k+1)*M) (width k M D) :=
  sramMedianRows k M 0 le_rfl

def aggregate (D : ℕ) (rows : Fin (2*k+1) → Fin M → ℕ) (i : Fin M) :=
  (sramFinalState (machine k M D) (fun _ => false) (matrix D rows)).readMemNat i.val

noncomputable def decode (D : ℕ) (a : Fin M → ℕ) (i : Fin M) : ℝ :=
  (((min (a i) (2*D) : ℕ) : ℝ) - D) / D

theorem correct (hD : 0 < D) (rows : Fin (2*k+1) → Fin M → ℕ) (i : Fin M) :
    rowDecode D (aggregate D rows i) = realMedian (fun r => decode D (rows r) i) := by
  have hn : (2*k+1)*M ≤ 2^(width k M D) :=
    Nat.le_trans (by unfold width; omega) Nat.lt_two_pow_self.le
  have hw : 2*k+1 < 2^(width k M D) :=
    Nat.lt_of_le_of_lt (by unfold width; omega) Nat.lt_two_pow_self
  have h := sramMedianRows_correct (R := 8) (base := 0) le_rfl
    (Nat.zero_add _).le hn hw (fun _ => false) (matrix D rows)
    (rowDecode D) (rowDecode_strictMono _ hD) i
  simpa only [Nat.zero_add,rowDecode,matrix_word,aggregate,machine,decode] using h

variable {α β γ d : Type} [Fintype d] [DecidableEq d] {B : ℕ}

theorem assoc (P : AdaptiveBatchProtocol d α B) (f : α → AdaptiveBatchProtocol d β B)
    (g : β → AdaptiveBatchProtocol d γ B) :
    protoBind (protoBind P f) g = protoBind P (fun a => protoBind (f a) g) := by
  induction P with
  | halt => rfl
  | step _ _ _ _ _ _ ih => simp only [protoBind,ih]

theorem map_repeated (P : AdaptiveBatchProtocol d α B) (f : α → β) (n : ℕ) :
    protoRepeat n (protoMap f P) =
      protoMap (fun v i => f (v i)) (protoRepeat n P) := by
  induction n with
  | zero =>
    change AdaptiveBatchProtocol.halt _ = AdaptiveBatchProtocol.halt _
    congr 1
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    unfold protoRepeat at ih ⊢
    rw [protoSeq,protoSeq,ih]
    simp only [protoMap,assoc,protoBind]
    congr 1
    funext v
    congr 1
    funext a
    congr 1
    funext i
    cases i using Fin.lastCases <;> simp

noncomputable def amplified (k D : ℕ) (P : AdaptiveBatchProtocol d (Fin M → ℕ) B) :=
  protoMap (fun rows i => rowDecode D (aggregate D rows i)) (protoRepeat (2*k+1) P)

theorem amplified_eq (hD : 0 < D) (k : ℕ) (P : AdaptiveBatchProtocol d (Fin M → ℕ) B) :
    amplified k D P = protoMap (fun (rows : Fin (2*k+1) → Fin M → ℝ) i =>
      realMedian (fun r => rows r i)) (protoRepeat (2*k+1) (protoMap (decode D) P)) := by
  rw [map_repeated]
  simp only [amplified,protoMap,assoc,protoBind,correct hD]



open WUP.Foundations.MedianRows NatExpr

private lemma loop_nodes {p : ℕ → SRamProg 8 M D} {C : ℕ}
    (hp : ∀ a, syntaxNodes (p a) = C) (l : List ℕ) :
    syntaxNodes (loop p l) = 1 + l.length*(C+1) := by
  induction l with
  | nil => simp [loop,syntaxNodes]
  | cons a l ih => simp [loop,syntaxNodes,ih,hp,Nat.add_mul]; omega

def nodes (k M : ℕ) :=
  1 + M * (7 + (2*k+1)*(19+(2*k+1)*8+1)+1)



theorem machine_resources (k M D : ℕ) :
    sramMaxCoins (machine k M D) = 0 ∧
    syntaxNodes (machine k M D) ≤ nodes k M ∧
    sramWorstBitOps (machine k M D) ≤
      M*(2*k+1)^2*(64*sramMemOpCost ((2*k+1)*M) (width k M D)) := by
  refine ⟨sramMedianRows_maxCoins _, ?_, sramMedianRows_cost _⟩
  let N := (2*k+1)*M
  let W := width k M D
  have ht : ∀ a, syntaxNodes (tick (N := N) (W := W) (R := 8) le_rfl a) = 7 := by
    intro a
    rfl
  have hu (l : List ℕ) : ∀ a,
      syntaxNodes (trial (N := N) (W := W) (R := 8) le_rfl k l a) = 19 + l.length*8 := by
    intro a
    simp only [trial,start,finish,syntaxNodes,loop_nodes ht]
    omega
  have hv : ∀ a, syntaxNodes (col (N := N) (W := W) (R := 8) le_rfl k M 0 a) =
      7+(2*k+1)*(19+(2*k+1)*8+1) := by
    intro a
    simp only [col, syntaxNodes,loop_nodes (hu _),List.length_ofFn]
    omega
  rw [machine,sramMedianRows,loop_nodes hv,List.length_range,nodes]

end WUP.PauliTomography.UniformMedian
