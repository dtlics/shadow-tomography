import WUP.PauliTomography.UniformWordDecode
import WUP.PauliTomography.UniformRatioMachine

/-! Row-major input records for the pilot and postprocessing machines. -/
namespace WUP.PauliTomography.UniformPilot
open WUP.Foundations
set_option maxHeartbeats 800000
variable {n M V T R N W : ℕ}

def rect {k l : ℕ} (f : Fin k → Fin l → ℕ) (j : ℕ) :=
  if h : j < k*l then
    let ab : Fin k × Fin l := finProdFinEquiv.symm ⟨j,h⟩
    f ab.1 ab.2
  else 0

theorem rect_spec {k l : ℕ} (f : Fin k → Fin l → ℕ) (a : Fin k) (b : Fin l) :
    a.val*l+b.val < k*l ∧ rect f (a.val*l+b.val) = f a b := by
  have he : (finProdFinEquiv (a,b)).val = a.val*l+b.val := by
    simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  rw [← he,rect,dite_eq_left (finProdFinEquiv (a,b)).isLt]
  exact ⟨(finProdFinEquiv (a,b)).isLt,
    congrArg (fun ij : Fin k × Fin l => f ij.1 ij.2) (finProdFinEquiv.symm_apply_apply (a,b))⟩

def pairRect {k l : ℕ} (f g : Fin k → Fin l → ℕ) :=
  rect (fun a (b : Fin (2*l)) =>
    if h : b.val < l then f a ⟨b,h⟩ else g a ⟨b.val-l,by omega⟩)

theorem pairRect_spec {k l : ℕ} (f g : Fin k → Fin l → ℕ) (a : Fin k) (b : Fin l) :
    a.val*(2*l)+l+b.val < k*(2*l) ∧
    pairRect f g (a.val*(2*l)+b.val) = f a b ∧
    pairRect f g (a.val*(2*l)+l+b.val) = g a b := by
  let z := fun (a : Fin k) (j : Fin (2*l)) =>
    if h : j.val < l then f a ⟨j,h⟩ else g a ⟨j.val-l,by omega⟩
  have hx := rect_spec z a ⟨b.val,by omega⟩
  have hy := rect_spec z a ⟨l+b.val,by omega⟩
  rw [Nat.add_assoc]
  refine ⟨hy.1,hx.2.trans ?_,hy.2.trans ?_⟩
  · simp [z,b.isLt]
  · simp [z]

def vBase (n M V : ℕ) := M*n+V*(2*n)
def pBase (n M V T : ℕ) := vBase n M V+T*(2*M)
def aBase (n M V T : ℕ) := pBase n M V T+3*M
def frameSize (n M V T : ℕ) := aBase n M V T+M

variable (P : Fin M → PauliString n) (outs : Fin V → Fin n → Qubit × Qubit)
    (votes : Fin T → Fin M → Option Bool)

def frame (j : ℕ) :=
  if j < M*n then rect (fun i b => pauliDigit (P i b)) j else
  if j < vBase n M V then
    pairRect (fun t b => (outs t b).1.val) (fun t b => (outs t b).2.val) (j-M*n)
  else
    pairRect (fun t i => (votes t i).isSome.toNat)
      (fun t i => ((votes t i).getD false).toNat) (j-vBase n M V)

def init (R N W : ℕ) :=
  sramInitState R N W (fun i => sramWrap W (frame P outs votes i.val))

theorem init_spec (hn : pBase n M V T ≤ N) (hw : 4 ≤ 2^W) (R : ℕ) :
    let m := fun j => ((init P outs votes R N W).readMemNat j).val
    pauliMemSpec P 0 m ∧ BellRows m (M*n) outs ∧ VoteRows m (vBase n M V) votes := by
  intro m
  have rd (j x : ℕ) (hj : j < N) (hx : x < 4) (he : frame P outs votes j = x) : m j = x := by
    have ht : 0 < N := Nat.zero_lt_of_lt hj
    simp only [m,init,sramInitState,SRamState.readMemNat,dite_eq_left ht,
      Nat.mod_eq_of_lt hj,sramWrap,he,Nat.mod_eq_of_lt (hx.trans_le hw)]
  unfold pBase vBase at hn
  refine ⟨?_,?_,?_⟩
  · intro i b
    obtain ⟨ha,hb⟩ := rect_spec (fun i b => pauliDigit (P i b)) i b
    refine rd _ _ (by omega) (pauliDigit_lt _) ?_
    rw [Nat.zero_add,frame,ite_eq_left ha,hb]
  · intro t b
    obtain ⟨ha,hb,hc⟩ := pairRect_spec (fun t b => (outs t b).1.val)
      (fun t b => (outs t b).2.val) t b
    constructor
    · refine rd _ _ (by omega) (lt_trans (outs t b).1.isLt (by decide)) ?_
      rw [frame,ite_eq_right (by omega),ite_eq_left (by unfold vBase; omega),
        show M*n+t.val*(2*n)+b.val-M*n = t.val*(2*n)+b.val by omega,hb]
    · refine rd _ _ (by omega) (lt_trans (outs t b).2.isLt (by decide)) ?_
      rw [frame,ite_eq_right (by omega),ite_eq_left (by unfold vBase; omega),
        show M*n+t.val*(2*n)+n+b.val-M*n = t.val*(2*n)+n+b.val by omega,hc]
  · intro t i
    obtain ⟨ha,hb,hc⟩ := pairRect_spec (fun t i => (votes t i).isSome.toNat)
      (fun t i => ((votes t i).getD false).toNat) t i
    have h4 (b : Bool) : b.toNat < 4 := by cases b <;> decide
    refine ⟨?_,(votes t i).getD false,?_,by cases votes t i <;> simp⟩
    · refine rd _ _ (by unfold vBase; omega) (h4 _) ?_
      rw [frame,ite_eq_right (by unfold vBase; omega),ite_eq_right (by omega),
        show vBase n M V+t.val*(2*M)+i.val-vBase n M V = t.val*(2*M)+i.val by omega,hb]
    · refine rd _ _ (by unfold vBase; omega) (h4 _) ?_
      rw [frame,ite_eq_right (by unfold vBase; omega),ite_eq_right (by omega),
        show vBase n M V+t.val*(2*M)+M+i.val-vBase n M V = t.val*(2*M)+M+i.val by omega,hc]

end WUP.PauliTomography.UniformPilot
