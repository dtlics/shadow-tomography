import WUP.PauliTomography.UniformReadoutSRam
import WUP.PauliTomography.UniformPathMachine
import WUP.PauliTomography.UniformSchedule
import WUP.PauliTomography.UniformExtraTransition

/-!
# Transition controller memory

The first six words hold the signed pilot and previous comparison fractions.
Subsequent blocks hold one prefix row each. Offsets and sign bits are
interleaved, with the batch index outside the slot index.
-/
set_option maxHeartbeats 2000000

namespace WUP.PauliTomography.UniformKernel
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo FeedbackRecord

def fraction (j : ℕ) : RatExpr :=
  ⟨⟨.load j, .load (j+1)⟩, .load (j+2)⟩

def push (p : RatPair) (rest : ℕ → ℕ) : ℕ → ℕ
  | 0 => p.num.toNat
  | 1 => (-p.num).toNat
  | 2 => p.den
  | j+3 => rest j

theorem push_rep (p : RatPair) (f : ℕ → ℕ) : (fraction 0).Rep (push p f) p := by
  refine ⟨?_, rfl⟩
  change (p.num.toNat : ℤ) - (-p.num).toNat = p.num
  omega

theorem push_rep₂ (p z : RatPair) (f : ℕ → ℕ) :
    (fraction 3).Rep (push p (push z f)) z := push_rep z f

def readFraction (x : RatExpr) (mem : ℕ → ℕ) : RatPair :=
  ⟨x.num.eval mem, max 1 (x.den.eval mem), le_max_left 1 _⟩

theorem readFraction_eq {x : RatExpr} {mem : ℕ → ℕ} {q : RatPair} (h : x.Rep mem q) :
    readFraction x mem = q := by
  cases q with
  | mk num den hd =>
    obtain ⟨h₁,h₂⟩ := h
    dsimp only at h₁ h₂
    simp [readFraction,h₁,h₂,max_eq_right (show 1 ≤ den from hd)]

def slab {B N : ℕ} (shots : Fin B → Fin N → Bool × ℕ) (j : ℕ) : ℕ :=
  let x := j / 2
  if h : x / N < B ∧ x % N < N then
    let t := shots ⟨_,h.1⟩ ⟨_,h.2⟩
    if j % 2 = 0 then t.1.toNat else t.2
  else 0

lemma slab_at {B N : ℕ} (shots : Fin B → Fin N → Bool × ℕ) (l : Fin B) (s : Fin N) :
    slab shots (2*(l.val*N+s.val)) = (shots l s).1.toNat ∧
    slab shots (2*(l.val*N+s.val)+1) = (shots l s).2 := by
  have hd : (l.val*N+s.val)/N = l.val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by have := s.isLt; omega : 0 < N),
      Nat.div_eq_of_lt s.isLt, zero_add]
  have hm : (l.val*N+s.val)%N = s.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt s.isLt]
  let x := l.val*N+s.val
  have h₁ : 2*x / 2 = x := by omega
  have h₂ : (2*x+1)/2 = x := by omega
  have h₃ : 2*x % 2 = 0 := by omega
  have h₄ : (2*x+1)%2 = 1 := by omega
  change slab shots (2*x) = _ ∧ slab shots (2*x+1) = _
  change x / N = _ at hd
  change x % N = _ at hm
  simp [slab, h₁, h₂, h₃, h₄, hd, hm, l.isLt, s.isLt]

variable {n m G : ℕ}
noncomputable abbrev Dy (a : ℕ) := (2:ℝ)^(-(a:ℤ))
abbrev Prefix (a u : ℕ) (db : DetSavedGroupBundle n m G) :=
  DepPrefix (oneTransitionStepV (Dy a) (Dy u) db.toIdeal)

noncomputable def batch (a : ℕ) := Schedule.batch (Nat.ceil pauliLambda) a

def rounds (r B k : ℕ) := if k = 0 then 256*r*B else B
def slots (t₀ t k : ℕ) := if k = 0 then t₀ else t
def capacity (r B : ℕ) := 256*r*B+B
def depth (t₀ t : ℕ) := 4^t₀ + 4^t
def stride (r B t₀ t : ℕ) := 2*(capacity r B*depth t₀ t)
def address (r B t₀ t k : ℕ) := 6+k*stride r B t₀ t
abbrev old (db : DetSavedGroupBundle n m G) (i : Fin m) := (db.circ (db.grp i)).slotExp
abbrev newSlots (db : DetSavedGroupBundle n m G) (u : ℕ) := pauliSlotCountExp m db.k u

noncomputable def unpack (a u : ℕ) (db : DetSavedGroupBundle n m G) (i : Fin m) (k : ℕ)
    (y : oneTransitionStepV (Dy a) (Dy u) db.toIdeal k) :=
  fun (l : Fin (if k = 0 then rotStep (pauliR (Dy a)) 1 * pauliB (Dy a) else pauliB (Dy a)))
    (s : Fin (oneTransitionN (Dy u) db.toIdeal k i)) =>
      let q := oneTransitionShotEquiv (Dy u) db.toIdeal k ⟨i,s⟩
      ((y l q).1, (y l q).2.val)

noncomputable def tape (a u : ℕ) (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    (i : Fin m) {d : ℕ} (pref : Prefix a u db d) :=
  let w := stride (Schedule.radius a) (batch a) (old db i) (newSlots db u)
  push (p i) (push (z i) (rectangle fun (k : Fin d) (j : Fin w) =>
    slab (unpack a u db i k.val (depGet k.val k.isLt pref)) j.val))

theorem nslots (u : ℕ) (db : DetSavedGroupBundle n m G) (i : Fin m) (k : ℕ) :
    oneTransitionN (Dy u) db.toIdeal k i = 4 ^ slots (old db i) (newSlots db u) k := by
  unfold oneTransitionN slots
  split
  · rfl
  · exact pauliSlotCount_eq_pow_four_exp db.hk

theorem room (a u : ℕ) (db : DetSavedGroupBundle n m G) (i : Fin m) (k : ℕ) :
    2*((if k = 0 then rotStep (pauliR (Dy a)) 1 * pauliB (Dy a) else pauliB (Dy a)) *
      oneTransitionN (Dy u) db.toIdeal k i) ≤
    stride (Schedule.radius a) (batch a) (old db i) (newSlots db u) := by
  rw [nslots, rotStep_one_eq, Schedule.radius_eq a, Schedule.integerBatch a]
  unfold stride capacity depth slots batch
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul <;> split <;> first | exact Nat.le_add_right _ _ | exact Nat.le_add_left _ _

theorem tape_rows (a u : ℕ) (db : DetSavedGroupBundle n m G) (p z : Fin m → RatPair)
    (i : Fin m) {d : ℕ} (pref : Prefix a u db d) (k : Fin d) :
    TransitionRows (tape a u db p z i pref)
      (address (Schedule.radius a) (batch a) (old db i) (newSlots db u) k.val)
      a u db k.val (depGet k.val k.isLt pref) i := by
  let w := stride (Schedule.radius a) (batch a) (old db i) (newSlots db u)
  let f := fun (k : Fin d) (j : Fin w) => slab (unpack a u db i k.val (depGet k.val k.isLt pref)) j.val
  have hget (j : ℕ) (hj : j < w) : tape a u db p z i pref (6 + k.val*w + j) = f k ⟨j,hj⟩ := by
    rw [Nat.add_assoc, Nat.add_comm 6]
    exact rectangle_get f k ⟨j,hj⟩
  unfold TransitionRows
  intro α v B N l s
  let x := l.val*N+s.val
  have h : 2*x+1 < w := by
    have h₁ : 2*(B*N) ≤ w := room a u db i k.val
    have h₂ := Nat.mul_le_mul_right N l.isLt
    rw [Nat.succ_mul] at h₂
    unfold x
    omega
  change tape a u db p z i pref (6+k.val*w+2*x) = _ ∧
    tape a u db p z i pref (6+k.val*w+2*x+1) = _
  rw [Nat.add_assoc _ (2*x) 1, hget _ (by omega), hget _ h]
  exact slab_at (unpack a u db i k.val (depGet k.val k.isLt pref)) l s

end WUP.PauliTomography.UniformKernel

