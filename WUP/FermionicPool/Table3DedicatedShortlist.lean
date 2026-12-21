import WUP.FermionicPool.Table3DedicatedFirst
import WUP.FermionicPool.Table3DedicatedQuantized
import WUP.FermionicPool.Table3DedicatedTopK

noncomputable section
namespace WUP.FermionicPool.Dedicated
open WUP.Foundations CostedBatchProtocol
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {n : ℕ} {isOcc : Fin n → Bool}

def shortlistSize (isOcc : Fin n → Bool) (H : FermionicObjective n) (ε : ℝ) :=
  min (Nat.floor ((H.lambdaH/ε)^4 / (n : ℝ)) + 1) (Fintype.card (ExcitationCandidate n isOcc))

def shortlistGood (H : FermionicObjective n) (ε : ℝ)
    (ρ : MState (QubitVec n)) (out : Finset (ExcitationCandidate n isOcc)) : Prop :=
  out.card = shortlistSize isOcc H ε ∧
    ∃ c ∈ out, ∀ d : ExcitationCandidate n isOcc, |d.grad H ρ| ≤ |c.grad H ρ| + 5*ε/8

def shortlistWork (isOcc : Fin n → Bool) (H : FermionicObjective n) (ε δ : ℝ) : ℝ :=
  let N := 2*firstN H ε δ
  let K := (Finset.univ : Finset (ExcitationCandidate n isOcc)).toList.length
  let W := decisionWidth K (dedicatedBits N (H.lambdaH/ε))
  (firstWork H ε δ : ℝ) + dedicatedRecordCost n N (H.lambdaH/ε) + decisionWork K W

theorem shortlistSpec (hn : 2 ≤ n)
    (hne : (Finset.univ : Finset (ExcitationCandidate n isOcc)).Nonempty)
    (H : FermionicObjective n) (hlam : 0 < H.lambdaH)
    {ε δ : ℝ} (hε : 0 < ε) (hL : 1 ≤ H.lambdaH/ε)
    (hLn : H.lambdaH/ε < n) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ P : Table3Controller n 2 (Finset (ExcitationCandidate n isOcc)),
      Rows12Spec P.erase (firstN H ε δ) (shortlistWork isOcc H ε δ) δ (shortlistGood H ε) := by
  obtain ⟨P,hP⟩ := firstSpec hn hne H hε hL hLn hd hd'
  let N := 2*firstN H ε δ
  let L := H.lambdaH/ε
  let S := (Finset.univ : Finset (ExcitationCandidate n isOcc))
  let K := S.toList.length
  let k := shortlistSize isOcc H ε
  let b := dedicatedBits N L
  let W := decisionWidth K b
  have hk : k ≤ Fintype.card (ExcitationCandidate n isOcc) := min_le_right _ _
  obtain ⟨prog,hcoin,hwork,hout⟩ := dedicatedTopK b k hk
  let f := fun x : Fin (2*n) → Samples n N =>
    dedicatedState isOcc H ε (fun i => (x i).2) W
  let fgood := fun ρ (st : SRamState 11 (3*K) W) =>
    ∃ x, firstGood isOcc H ε ρ x ∧ st = (f x).val
  have hload : ∀ x, ((f x).steps : ℝ) ≤ (dedicatedRecordCost n N L : ℝ) :=
    fun x => Nat.cast_le.mpr (dedicatedState_steps isOcc H ε (fun i => (x i).2) W)
  have hf := hP.compute f hload (F := fgood) (fun _ x hx => ⟨x,hx,rfl⟩)
  let Q : Table3Controller n 2 (Finset (ExcitationCandidate n isOcc)) :=
    .bind (.bind P (fun x => .bits (f x))) (fun st =>
      .bind (.ram prog hcoin st) (fun out => .bits (.pure (decisionTop S k out))))
  refine ⟨Q, hf.finish prog hcoin id (decisionTop S k) (Nat.cast_le.mpr hwork)
    (F := shortlistGood H ε) ?_⟩
  rintro ρ _ ⟨x,⟨star,hstar,hok,hbad⟩,rfl⟩
  let y : DedicatedSamples n N := fun i => (x i).2
  let z := (dedicatedRecords isOcc H ε y).val
  have hz : ∀ c, 32*(z c).natAbs < 2^W := fun c =>
    (Nat.mul_le_mul_left 32 (dedicatedRecords_le H hlam hε hL y c)).trans_lt
      (decisionWidth_spec K b).2.2
  rw [id_eq, show (f x).val = decisionState W S z from dedicatedState_val isOcc H ε y W]
  let out := decisionTop S k (sramFinalState prog (fun _ => false) (decisionState W S z))
  obtain ⟨hc, hdom, _⟩ := hout z hz
  refine ⟨hc,?_⟩
  by_cases ha : Fintype.card (ExcitationCandidate n isOcc) ≤ Nat.floor (L^4 / (n:ℝ))+1
  · have hu : out = Finset.univ := Finset.eq_univ_of_card _ (hc.trans (min_eq_right ha))
    refine ⟨star, by change star ∈ out; rw [hu]; exact Finset.mem_univ _, ?_⟩
    intro d
    linarith [hstar d]
  · have ht : out.card = Nat.floor (L^4 / (n:ℝ))+1 := hc.trans (min_eq_left (le_of_not_ge ha))
    obtain ⟨c,hc',hle⟩ := dedicatedTopK_retains (out := out) (x := z)
      (dedicatedScale_pos N H hlam ε) hε.le hdom
      (fun d => d.estGrad H (fun i T => (y i T).mean)) (fun d => d.grad H ρ)
      star (dedicatedRecords_err H hlam hε hL y) hok
      (by rw [ht]; exact Nat.lt_succ_of_le hbad)
    exact ⟨c,hc',fun d => (hstar d).trans hle⟩

end WUP.FermionicPool.Dedicated
