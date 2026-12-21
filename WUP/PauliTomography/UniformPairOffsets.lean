import WUP.PauliTomography.UniformKernel
import WUP.PauliTomography.UniformPairPolyBase

namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.WeakMeasurement

noncomputable def offsets {d : Type} [Fintype d] [DecidableEq d] {B : ℕ} :
    (S : ℕ) → (cellExp : Fin S → ℕ) → (M_shot : Fin S → ℕ) →
    (hM : ∀ q : Fin S, M_shot q = 2 ^ (cellExp q)) →
    AdaptiveBatchProtocol d (∀ q : Fin S, Fin (M_shot q)) B
  | 0, _, _, _ => .halt (fun q => Fin.elim0 q)
  | S + 1, cellExp, M_shot, hM =>
      have hpos : 0 < 2 ^ (cellExp (Fin.last S)) := pow_pos (by norm_num) _
      protoBind (offsets S (fun q => cellExp q.castSucc) (fun q => M_shot q.castSucc)
          (fun q => hM q.castSucc)) fun pref =>
        protoMap (fun c : Fin (2 ^ (cellExp (Fin.last S))) =>
            Fin.snoc (α := fun q => Fin (M_shot q)) pref (Fin.cast (hM (Fin.last S)).symm c))
          (protoConstRand hpos (UniformKernel.draw (cellExp (Fin.last S))))

lemma offsetDraw_eq (k : ℕ) [Nonempty (Fin (2^k))] :
    UniformKernel.draw k = unifProb (α := Fin (2^k)) := by
  rw [UniformKernel.draw_eq]
  ext i
  change (1 : ℝ) / ((2^k : ℕ) : ℝ) = _
  simp [unifProb]; rfl

theorem offsets_eq {d : Type} [Fintype d] [DecidableEq d] {B : ℕ}
    (S : ℕ) (cellExp M : Fin S → ℕ) (hM : ∀ i, M i = 2 ^ cellExp i) :
    offsets (d := d) (B := B) S cellExp M hM = detOffsetCellsProto S cellExp M hM := by
  induction S with
  | zero => rfl
  | succ S ih =>
    have : Nonempty (Fin (2 ^ (cellExp (Fin.last S)))) :=
      ⟨⟨0, Nat.two_pow_pos _⟩⟩
    rw [offsets, detOffsetCellsProto, ih, offsetDraw_eq]

def offsetWork (k : ℕ) := sramWorstBitOps
  (sramUnifDyadicDraw (R := 2) (M_mem := 0) (W := k) k 0 1)

def offsetBudget (U : ℕ) := (8*U+4)*(U+1)+U

theorem offsetBudget_poly : Poly offsetBudget :=
  ((((Poly.const 8).mul Poly.id).add (Poly.const 4)).mul
    (Poly.id.add (Poly.const 1))).add Poly.id

theorem offsetWork_le {k U : ℕ} (hk : k ≤ U) : offsetWork k ≤ offsetBudget U := by
  refine (sramUnifDyadicDraw_worstBitOps k 0 1).trans ?_
  have h : sramWordWidth k ≤ U+1 := by unfold sramWordWidth; omega
  unfold offsetBudget
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) h) hk

end WUP.PauliTomography.UniformPair
