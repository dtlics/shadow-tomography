import WUP.Foundations.SKTraceBudget
import WUP.PauliTomography.UniformPulseWord

/-! A reservation in units of the original accounting pays the original
overhead and also an independent bit trace for every SK invocation.
The exchange rate is uniform over arbitrary histories and is monotone
in the containing reservation. -/
noncomputable section
namespace WUP.PauliTomography.PulseTrace
open WUP.Foundations SKTrace
variable {q s R p : ℕ}

def factor := (bitCap_poly 1).choose
def degree := (bitCap_poly 1).choose_spec.choose
def rate (x : ℕ) := 1 + factor * (x+1)^degree
def charge (x : ℕ) := x * rate x

theorem rate_mono : Monotone rate := by
  intro a b h
  unfold rate
  gcongr

theorem mono : Monotone charge :=
  fun _ _ h => Nat.mul_le_mul h (rate_mono h)

theorem base (x : ℕ) : x ≤ charge x :=
  Nat.le_mul_of_pos_right _ (show 0 < rate x by unfold rate; omega)

theorem add (a b : ℕ) : charge a + charge b ≤ charge (a+b) := by
  unfold charge
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (rate_mono (Nat.le_add_right _ _)))
    (Nat.mul_le_mul_left _ (rate_mono (Nat.le_add_left _ _)))

theorem reps (a b : ℕ) : a * charge b ≤ charge (a*b) := by
  induction a with
  | zero => simp [charge]
  | succ a ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (Nat.add_le_add_right ih _).trans (add _ _)

theorem sum {ι : Type*} (t : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ t, charge (f i) ≤ charge (∑ i ∈ t, f i) := by
  unfold charge
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi =>
    Nat.mul_le_mul_left _ (rate_mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi))

theorem rz_cert (θ : RatPair) (hp : 1 ≤ p) :
    Certified 1 p (rzFiniteEntryMat θ (finiteEntryBits 1 p)) := by
  refine certify_of_approx hp (V := (rzMat θ.toReal).submatrix q1Equiv q1Equiv) ?_
    (rzFiniteEntryMat_approx θ _)
  rw [Matrix.mem_unitaryGroup_iff]
  ext x y
  change ∑ k : QubitVec 1, rzMat θ.toReal (q1Equiv x) (q1Equiv k) *
    star (rzMat θ.toReal (q1Equiv y) (q1Equiv k)) = if x = y then 1 else 0
  rw [Equiv.sum_comp q1Equiv (fun b => rzMat θ.toReal (q1Equiv x) b * star (rzMat θ.toReal (q1Equiv y) b))]
  have h := congrFun₂ (Matrix.mem_unitaryGroup_iff.mp (rzMat_unitary θ.toReal))
    (q1Equiv x) (q1Equiv y)
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply, q1Equiv.injective.eq_iff] using h

def rotation (u : PulseTerm q) (R p : ℕ) :=
  (tFiniteSynthComp 1 p (u.matrix R p)).raw.val

theorem rotation_eq (u : PulseTerm q) (R p : ℕ) :
    rotation u R p = u.rotation R p := by
  rw [rotation, tFiniteSynthComp_raw, PulseTerm.matrix_eq]
  rfl

def extra (u : PulseTerm q) (R p : ℕ) := tracedBits 1 p (u.matrix R p)

theorem term (u : PulseTerm q) (s R : ℕ) (hp : 1 ≤ p) :
    Certified 1 p (u.matrix R p) ∧ rotation u R p = u.rotation R p ∧
    u.work s R p + extra u R p ≤ charge (u.work s R p) := by
  have hc : Certified 1 p (u.matrix R p) := by rw [PulseTerm.matrix_eq]; exact rz_cert _ hp
  refine ⟨hc,rotation_eq _ _ _,?_⟩
  have hw : p ≤ u.work s R p := by
    unfold PulseTerm.work
    dsimp only
    apply le_trans _ (Nat.le_add_left _ _)
    apply le_trans _ (Nat.le_mul_of_pos_left _ (by positivity))
    exact (show p ≤ _ by omega : p ≤ q+s+R+p+u.coeff.width+(u.rotation R p).length+7).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have h : bitCap 1 p ≤ factor * (p+1)^degree := (bitCap_poly 1).choose_spec.choose_spec p
  unfold charge rate
  rw [mul_add,mul_one]
  exact Nat.add_le_add_left ((hc.charged.trans h).trans
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hw) _)).trans
      (Nat.le_mul_of_pos_left _ (hp.trans hw)))) _

def surcharge (U : Fin s → PulseTerm q) (R p : ℕ) :=
  (R+1) * ∑ i, extra (U i) R p

open PulseTerm

theorem pulse_le (U : Fin s → PulseTerm q) (R : ℕ) (hp : 1 ≤ p) :
    pulseWork U R p + surcharge U R p ≤ charge (pulseWork U R p) := by
  unfold pulseWork surcharge
  rw [← mul_add, add_assoc, ← Finset.sum_add_distrib]
  refine le_trans ?_ (reps _ _)
  refine Nat.mul_le_mul_left _ (le_trans (Nat.add_le_add (base _) ?_) (add _ _))
  exact (Finset.sum_le_sum (fun i _ => (term (U i) s R hp).2.2)).trans
    (sum Finset.univ (fun i => (U i).work s R p))

def emit (u : PulseTerm q) (R p : ℕ) : List (CliffordTGate q) :=
  match firstSupportQubit u.label with
  | none => []
  | some j =>
    let C := pauliBasisWord u.label ++ cnotLadderWord u.label j
    C ++ liftCliffordTWord j (rotation u R p) ++ cliffordTInvWord C

def slice : {s : ℕ} → (Fin s → PulseTerm q) → ℕ → ℕ → List (CliffordTGate q)
  | 0, _, _, _ => []
  | s+1, U, R, p => emit (U (Fin.last s)) R p ++ slice (fun j => U j.castSucc) R p

def word (U : Fin s → PulseTerm q) (R p : ℕ) := repeatCliffordTWord R (slice U R p)

theorem word_eq (U : Fin s → PulseTerm q) (R p : ℕ) :
    word U R p = PulseTerm.pulse U R p := by
  unfold word PulseTerm.pulse
  congr 1
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [slice, PulseTerm.slice, ih, emit, rotation_eq]
    rfl

end WUP.PauliTomography.PulseTrace

