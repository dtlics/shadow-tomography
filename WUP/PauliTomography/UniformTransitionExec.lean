import WUP.PauliTomography.UniformTransition
import WUP.PauliTomography.UniformReadoutTotal

/-! # Total execution from the measured prefix
All three words of each exact fraction fit in the allocated width.
The compilation uses no random bits beyond the observed inputs. -/

namespace WUP.PauliTomography.UniformKernel
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo

def Exec (x : RatExpr) (mem : ℕ → ℕ) (M b K : ℕ) (q : RatPair) : Prop :=
  let W := RatExpr.width M b K
  let A := x.compile K M W
  let s := FeedbackRecord.state K M W mem
  (∀ cs, RatExpr.Holds q s (execSRam A cs s).1) ∧ PulseFits W q ∧
    sramMaxCoins A = 0 ∧ sramWorstBitOps A ≤ K*(40*(M+W+2)^2) ∧
    NatExpr.syntaxNodes A ≤ 7*K+2

theorem exec_of_valid {x : RatExpr} {mem : ℕ → ℕ} {M b K : ℕ} {q : RatPair}
    (h : RatExpr.Valid mem M b K x q) (hb : 0 < b) (hK : 0 < K)
    (hm : ∀ i, mem i < 2^b) : Exec x mem M b K q := by
  unfold Exec
  intro W A s
  have hw : b ≤ W := (Nat.le_mul_of_pos_right b hK).trans (Nat.le_add_left _ _)
  have he (cs : ℕ → Bool) : RatExpr.Holds q s (execSRam A cs s).1 :=
    h.exec hb (fun i _ => hm i) cs s (fun i hi =>
      FeedbackRecord.read_state mem K hi rfl ((hm i).trans_le (Nat.pow_le_pow_right (by decide) hw)))
  refine ⟨he, ?_, h.resources⟩
  let t := (execSRam A (fun _ => false) s).1
  have hd := (he (fun _ => false)).2.2
  rw [PulseFits, ← hd.1, ← hd.2]
  have h₁ := (t.regs (NatExpr.slot K 0)).isLt
  have h₂ := (t.regs (NatExpr.slot K 1)).isLt
  exact ⟨by omega, (t.regs (NatExpr.slot K 2)).isLt⟩

lemma push_lt {b : ℕ} {p : RatPair} {f : ℕ → ℕ}
    (hp : PulseFits b p) (hf : ∀ i, f i < 2^b) : ∀ i, push p f i < 2^b := by
  obtain ⟨hn,hd⟩ := hp
  intro i
  match i with
  | 0 => simp only [push]; omega
  | 1 => simp only [push]; omega
  | 2 => exact hd
  | j+3 => exact hf j

variable {n m G V a u b d : ℕ}

lemma bell_lt (P : PauliString n) (p : RatPair) (ys : Fin V → Fin n → Qubit × Qubit)
    (hp : PulseFits b p) : ∀ i, bellTape P p ys i < 2^bellBits b V := by
  apply push_lt (hp.mono (by unfold bellBits; omega))
  intro i
  have hh : 4 ≤ 2^bellBits b V :=
    Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by unfold bellBits; omega)
  split
  · exact lt_of_lt_of_le (by cases P _ <;> decide : pauliDigit _ < 4) hh
  · unfold FeedbackRecord.bellBlock FeedbackRecord.rectangle
    split
    · unfold FeedbackRecord.bellWord
      split <;> exact Fin.isLt _ |>.trans_le (by omega)
    · omega

theorem bell_exec (P : PauliString n) (p : RatPair) (ys : Fin V → Fin n → Qubit × Qubit)
    (hV : 0 < V) (hp : PulseFits b p) :
    let mem := bellTape P p ys
    let out := update P p ys
    Exec (tally n V) mem (bellCells n V) (bellBits b V) (bellSize n V) out.1 ∧
    Exec (flag n V) mem (bellCells n V) (bellBits b V) (bellSize n V) (RatPair.ofNat out.2.toNat) := by
  rw [update_eq P p ys hV]
  have h := bellValid P p ys hV b
  have hb : 0 < bellBits b V := by unfold bellBits; omega
  have hk : 0 < bellSize n V := by unfold bellSize; omega
  exact ⟨exec_of_valid h.1 hb hk (bell_lt P p ys hp), exec_of_valid h.2 hb hk (bell_lt P p ys hp)⟩

noncomputable abbrev localBits (a u b : ℕ) (db : DetSavedGroupBundle n m G) (i : Fin m) :=
  fieldBits (Schedule.radius a) (batch a) (old db i) (newSlots db u) db.tExp u b

lemma slab_lt {B N W : ℕ} (f : Fin B → Fin N → Bool × ℕ)
    (h : ∀ l s, (f l s).2 < W) (hW : 2 ≤ W) (j : ℕ) :
    slab f j < W := by
  unfold slab
  dsimp only
  split
  · split
    · exact lt_of_le_of_lt (Bool.toNat_le _) (by omega)
    · exact h _ _
  · omega

lemma tape_lt (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    (pref : Prefix a u db d) (i : Fin m) (hp : PulseFits b (p i)) (hz : PulseFits b (z i)) :
    ∀ j, tape a u db p z i pref j < 2^localBits a u b db i := by
  have hle : b ≤ localBits a u b db i := by unfold localBits fieldBits UniformPath.bits; omega
  have hbit : 2 ≤ 2^localBits a u b db i := by
    exact Nat.pow_le_pow_right (n := 2) (i := 1) (by decide)
      (by unfold localBits fieldBits UniformPath.bits; omega)
  apply push_lt (hp.mono hle)
  apply push_lt (hz.mono hle)
  intro j
  unfold FeedbackRecord.rectangle
  split
  · have small (k : Fin d) (idx : ℕ) :
        slab (unpack a u db i k.val (depGet k.val k.isLt pref)) idx < 2^localBits a u b db i := by
      have hcell (s : Fin (oneTransitionN (Dy u) db.toIdeal k.val i)) :
          let q := oneTransitionShotEquiv (Dy u) db.toIdeal k.val ⟨i,s⟩
          oneTransitionM (Dy u) db.toIdeal k.val q ≤ 2^localBits a u b db i := by
        intro q
        let t := slots (old db i) (newSlots db u) k.val
        let v := slots db.tExp u k.val
        have ht : t ≤ depth (old db i) (newSlots db u) := by
          refine Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) t).trans ?_)
          unfold t slots depth
          split
          · exact Nat.le_add_right _ _
          · exact Nat.le_add_left _ _
        have hv : v ≤ db.tExp + u := by unfold v slots; split <;> omega
        have hi : ((oneTransitionShotEquiv (Dy u) db.toIdeal k.val).symm q).1 = i := by simp [q]
        have hu : (if k.val = 0 then db.toIdeal.t else Dy u) = Dy v := by
          dsimp only [v, slots, Dy, DetSavedGroupBundle.toIdeal]; split <;> rfl
        unfold oneTransitionM
        rw [hi, nslots, hu]
        exact (pauliOffsetCellCount_eq_pow2 t v).le.trans (Nat.pow_le_pow_right (by decide)
          (by unfold localBits fieldBits UniformPath.bits; omega))
      apply slab_lt _ _ hbit
      intro l s
      exact ((depGet k.val k.isLt pref l _).2.isLt).trans_le (hcell s)
    exact small _ _
  · omega

theorem field_exec (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    (pref : Prefix a u db d) (i : Fin m) (j : Fin (1*(256*pauliR (Dy a))+1))
    (hle : j.val ≤ d) (hp : PulseFits b (p i)) (hz : PulseFits b (z i)) :
    let r := Schedule.radius a
    let B := batch a
    let t₀ := old db i
    let t := newSlots db u
    Exec (fieldExpr r B t₀ t db.tExp u j.val) (tape a u db p z i pref) (fieldCells r B t₀ t)
      (localBits a u b db i) (fieldSize r B t₀ t) (value a u db p z pref i j.val) := by
  rw [value_eq a u db p z pref i j hle]
  exact exec_of_valid (field_valid a u db p z pref i j hle b)
    (by unfold localBits fieldBits UniformPath.bits; omega) (by unfold fieldSize; omega) (tape_lt db p z pref i hp hz)

end WUP.PauliTomography.UniformKernel

