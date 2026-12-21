import WUP.PauliTomography.UniformPairFeedback
import WUP.PauliTomography.UniformPairPolyBase
import WUP.PauliTomography.UniformTransitionTape

/-! A field request contains a packed input and an expression with
public integer arguments. The same register budget works for all path
prefixes, all saved fields, and all measurement outcomes. -/

namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.InfoGain WUP.FeedbackInfo FeedbackRecord UniformPath

variable {n m G U : ℕ} {a : ℝ} {u : ℕ} {db : DetPairSavedBundle n m G}
    {p z : Fin m → RatPair} {d : ℕ}


structure Request where
  data : ℕ → ℕ
  cells : ℕ
  expr : RatExpr

def Request.result (x : Request) := UniformKernel.readFraction x.expr x.data

structure Request.Ready (U : ℕ) (x : Request) : Prop where
  cellBound : x.cells ≤ memory U U U
  mem : ∀ i, x.data i < 2^inputBits U
  valid : RatExpr.Valid x.data x.cells (inputBits U) (syntaxBound U) x.expr x.result

def Request.code (x : Request) (U : ℕ) :=
  x.expr.compile (syntaxBound U) x.cells (RatExpr.width x.cells (inputBits U) (syntaxBound U))

def fieldWork (U : ℕ) :=
  let N := memory U U U
  let K := syntaxBound U
  let W := RatExpr.width N (inputBits U) K
  (N+K+W+8)^2 + K * (40*(N+W+2)^2)


theorem capacity_poly : Poly (fun U => capacity U U) :=
  (((Poly.const 256).mul Poly.id).mul Poly.id).add Poly.id

theorem inputBits_poly : Poly inputBits := by
  have c := Poly.const
  have x := Poly.id
  exact (((((((c 512).mul x).add (c 256)).add ((c 4).mul x)).add capacity_poly).add
    (c (2*1))).add x).add (c 8)

lemma sumSize_poly {f g : ℕ → ℕ} (h : Poly f) (k : Poly g) :
    Poly (fun i => RatExpr.sumSize (f i) (g i)) :=
  ((Poly.const 3).add ((((Poly.const 3).mul k).add (Poly.const 9)).mul h)).add
    (((k.add (Poly.const 1)).mul h).mul h)

lemma predBound_poly : Poly predBound := by
  have c := Poly.const
  have read : Poly (fun i => readingSize 0 0 (capacity i i) 1) :=
    ((c 2).mul ((c (10*(2*(5+0*(3+25*0)))+40)).add
      ((c 7).add (capacity_poly.mul (c (4+1*11)))))).add (c 7)
  exact sumSize_poly ((c 2).mul ((c 256).mul Poly.id))
    (((c 2).mul ((c pathCoeffSize).add read)).add (c 7))

theorem syntaxBound_poly : Poly syntaxBound := by
  have c := Poly.const
  have p := predBound_poly
  have t := (c 4).mul p
  exact (p.add (t.add (c 103))).add
    (((c 12).mul (sumSize_poly Poly.id (t.add (c 7)))).add (c 469))

theorem fieldBits_poly : Poly fieldBits :=
  (Poly.id.add (Poly.const 8)).add (inputBits_poly.mul syntaxBound_poly)

theorem fieldWork_poly : Poly fieldWork := by
  have c := Poly.const
  have x := Poly.id
  have n : Poly (fun U => memory U U U) :=
    x.mul ((c 6).add ((((c 2).mul ((c 256).mul x)).add (c 1)).mul ((c 2).mul capacity_poly)))
  have k := syntaxBound_poly
  have w := ((c 1).add n).add (inputBits_poly.mul k)
  exact ((((n.add k).add w).add (c 8)).pow 2).add
    (k.mul ((c 40).mul (((n.add w).add (c 2)).pow 2)))

lemma Request.Ready.fits {x : Request} (h : x.Ready U) : Fits U x.result :=
  valid_fits h.valid le_rfl h.mem

theorem Request.Ready.machine {x : Request} (h : x.Ready U) :
    let K := syntaxBound U
    let W := RatExpr.width x.cells (inputBits U) K
    sramMaxCoins (x.code U) = 0 ∧ sramWorstBitOps (x.code U) ≤ fieldWork U ∧
    NatExpr.syntaxNodes (x.code U) ≤ 7*K+2 ∧
    ∀ (cs : ℕ → Bool) (s : SRamState (K+1) x.cells W),
      (∀ i < x.cells, (s.readMemNat i).val = x.data i) →
      RatExpr.Holds x.result s (execSRam (x.code U) cs s).1 := by
  intro K W
  obtain ⟨h1,h2,h3⟩ := h.valid.resources
  refine ⟨h1,h2.trans ?_,h3,h.valid.exec (by have := inputBits_lb U; omega)
    (fun i _ => h.mem i)⟩
  unfold fieldWork
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  unfold RatExpr.width
  have := h.cellBound
  gcongr

inductive Target (m : ℕ)
  | estimate (i : Fin m)
  | field (i : Fin m)
  | scalar

def targetExpr {m : ℕ} (r B t u : ℕ) (j : Fin (2*(256*r)+1)) (k : Target m) :=
  let c := fun i : Fin m => predict r B t u i.val j
  match k with
  | .estimate i => c i
  | .field i => uniformFieldExpr u (c i)
  | .scalar => verifConstantExpr u c

def targetValue {m : ℕ} (u : ℕ) (c : Fin m → RatPair) (k : Target m) :=
  match k with
  | .estimate i => c i
  | .field i => fieldCoeffRat u (c i)
  | .scalar => pairVerifC0Rat u c

noncomputable def request (a : ℝ) (u : ℕ) (db : DetPairSavedBundle n m G) (p z : Fin m → RatPair)
    (h : Prefix a u db d) (j : Fin (2*rotStep (pauliR a) 1+1)) (k : Target m) : Request :=
  ⟨tape a u db p z h, memory m (pauliR a) (pairB a),
    targetExpr (pauliR a) (pairB a) db.tExp u (pairIndex j) k⟩

variable {j : Fin (2*rotStep (pauliR a) 1+1)}

theorem request_valid (p z : Fin m → RatPair) (h : Prefix a u db d)
    (hd : d ≤ 2*(256*pauliR a)+1) (hj : j.val ≤ d)
    (Y : Fin (2*rotStep (pauliR a) 1+1) → Fin m → RatPair)
    (hY : ∀ (k : Fin j.val), Y ⟨k.val,k.isLt.trans j.isLt⟩ =
      readings a u db p z h ⟨k.val, k.isLt.trans_le hj⟩)
    (hM : m ≤ U) (ht : db.tExp ≤ U) (hu : u ≤ U) (hR : pauliR a ≤ U)
    (hB : pairB a ≤ U) (k : Target m) :
    let x := request a u db p z h j k
    RatExpr.Valid x.data x.cells (inputBits U) (syntaxBound U) x.expr
      (targetValue u (detPairPred Y j) k) := by
  have hv := pred_valid p z h hd hj Y hY ht hu hR hB
  have hb := inputBits_lb U
  cases k with
  | estimate i => exact (hv i).mono (by dsimp only [syntaxBound]; omega)
  | field i =>
    exact (uniformFieldExpr_valid (by omega) (by omega) (hv i)).mono (by dsimp only [syntaxBound]; omega)
  | scalar =>
    have hc : 4*m < 2^inputBits U := lt_of_le_of_lt (by omega : 4*m ≤ inputBits U)
      Nat.lt_two_pow_self
    refine (verifConstantExpr_valid (by omega) (by omega) hc hv).mono ?_
    unfold syntaxBound
    apply Nat.le_trans _ (Nat.le_add_left _ _)
    unfold RatExpr.sumSize
    gcongr

theorem request_eq (p z : Fin m → RatPair) (h : Prefix a u db d)
    (hd : d ≤ 2*(256*pauliR a)+1) (hj : j.val ≤ d)
    (Y : Fin (2*rotStep (pauliR a) 1+1) → Fin m → RatPair)
    (hY : ∀ (k : Fin j.val), Y ⟨k.val,k.isLt.trans j.isLt⟩ =
      readings a u db p z h ⟨k.val, k.isLt.trans_le hj⟩)
    (k : Target m) : (request a u db p z h j k).result = targetValue u (detPairPred Y j) k := by
  let U := m+db.tExp+u+pauliR a+pairB a
  exact UniformKernel.readFraction_eq (request_valid (U := U) p z h hd hj Y hY
    (by unfold U; omega) (by unfold U; omega) (by unfold U; omega) (by unfold U; omega)
    (by unfold U; omega) k).rep

theorem request_ready (p z : Fin m → RatPair) (h : Prefix a u db d)
    (hd : d ≤ 2*(256*pauliR a)+1) (hj : j.val ≤ d)
    (Y : Fin (2*rotStep (pauliR a) 1+1) → Fin m → RatPair)
    (hY : ∀ (k : Fin j.val), Y ⟨k.val,k.isLt.trans j.isLt⟩ =
      readings a u db p z h ⟨k.val, k.isLt.trans_le hj⟩)
    (hM : m ≤ U) (ht : db.tExp ≤ U) (hu : u ≤ U) (hR : pauliR a ≤ U)
    (hB : pairB a ≤ U)
    (hp : ∀ i, Small U (p i)) (hz : ∀ i, Small U (z i)) (k : Target m) :
    (request a u db p z h j k).Ready U := by
  refine ⟨?_, tape_lt h ht hu hp hz, ?_⟩
  · change memory m (pauliR a) (pairB a) ≤ _
    unfold memory block stride capacity
    gcongr
  · rw [request_eq p z h hd hj Y hY]
    exact request_valid p z h hd hj Y hY hM ht hu hR hB k

end WUP.PauliTomography.UniformPair
