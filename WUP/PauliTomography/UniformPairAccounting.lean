import WUP.PauliTomography.UniformPairTransitionCost

/-! Explicit sums over the shots of the paired transition. The bounds hold
for independent choices of the prefix and selector at each invocation,
so in particular for the choices on a consistent physical history. -/
namespace WUP.PauliTomography.UniformPair
open WUP.Foundations WUP.WeakMeasurement WUP.InfoGain WUP.FeedbackInfo
noncomputable section
set_option maxHeartbeats 1800000

section
variable {n m G U u E R P b : ℕ} {a : ℝ} {hr : 2 ≤ pauliR a}
  {db : DetPairSavedBundle n m G} {p z : Fin m → RatPair}

def Request.ops (U : ℕ) (x : Request) := sramWorstBitOps (x.code U)

private theorem sum_bound {N C : ℕ} {f : Fin N → ℕ} (h : ∀ i, f i ≤ C) :
    (∑ i, f i) ≤ N*C := by
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)

def shotOps (U : ℕ) (a : ℝ) (u : ℕ) (db : DetPairSavedBundle n m G)
    (p z : Fin m → RatPair) (R P b : ℕ)
    (j : Fin (2*rotStep (pauliR a) 1+1)) (h : Prefix a u db j.val)
    (pick : ∀ g, Fin (db.circ g).L_mix) :=
  let req := request a u db p z h j
  let offsets := ∑ _ : Fin m, offsetWork (if j.val = 0 then db.tExp else u)
  (if j.val = 0 then
    ∑ g, verifReadoutWork (db.circ g) R P b (fieldBits U) (pick g)
  else if j.val ≤ rotStep (pauliR a) 1 then
    trainPOVMWork db.P_pos u (fun i => online a u db p z j h (.estimate i)) R P (fieldBits U) +
      ∑ i, (req (.estimate i)).ops U
  else
    verifPOVMWork db.P_pos u (fun i => online a u db p z j h (.field i)) R P (fieldBits U) +
      ∑ i, (req (.field i)).ops U) + offsets

theorem CostedTransition.shot (c : CostedTransition U a u E hr db p z R P b)
    (j : Fin (2*rotStep (pauliR a) 1+1)) (h : Prefix a u db j.val)
    (pick : ∀ g, Fin (db.circ g).L_mix) :
    shotOps U a u db p z R P b j h pick ≤ shotBudget m G U := by
  have ho := sum_bound (N := m) fun _ => c.offsets j.val
  have hg := sum_bound fun g => c.initial g (pick g)
  obtain ⟨hx,ht,hv⟩ := c.stages j h
  have h1 := sum_bound fun i => (hx (.estimate i)).machine.2.1
  have h2 := sum_bound fun i => (hx (.field i)).machine.2.1
  dsimp only [shotOps, Request.ops, shotBudget]
  rw [Nat.succ_mul G, Nat.mul_add m]
  split_ifs at ho ⊢ <;> omega

theorem CostedTransition.path (c : CostedTransition U a u E hr db p z R P b)
    (h : ∀ j : Fin (2*rotStep (pauliR a) 1+1), Prefix a u db j.val)
    (pick : ∀ j : Fin (2*rotStep (pauliR a) 1+1), Fin (count a j.val) →
      ∀ g, Fin (db.circ g).L_mix) :
    (∑ j, ∑ l, shotOps U a u db p z R P b j (h j) (pick j l)) ≤
      (256*pauliR a*pairB a + 2*(256*pauliR a)*pairB a)*shotBudget m G U := by
  refine (Finset.sum_le_sum fun j _ => sum_bound (fun l => c.shot j (h j) (pick j l))).trans ?_
  rw [Fin.sum_univ_succ]
  simp only [count, Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, ite_false, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, rotStep_one_eq]
  exact le_of_eq (by ring)

end

def saveOps {n m G : ℕ} (U : ℕ) (α : ℝ) (u : ℕ) (db : DetPairSavedBundle n m G)
    (p z : Fin m → RatPair) (h : Prefix α u db (2*rotStep (pauliR α) 1+1)) :=
  let s := rotStep (pauliR α) 1
  let req := request α u db p z h
  ∑ j : Fin (256*pauliR α),
    let t := req ⟨j.val+1, by have := rotStep_one_eq (pauliR α); omega⟩
    let v := req ⟨s+j.val+1, by unfold s; have := rotStep_one_eq (pauliR α); omega⟩
    (∑ i, (t (.estimate i)).ops U) + (∑ i, (v (.field i)).ops U) + (v .scalar).ops U

variable {n m G U u E R P b : ℕ} {a : ℝ} {hr : 2 ≤ pauliR a}
  {db : DetPairSavedBundle n m G} {p z : Fin m → RatPair}

theorem CostedTransition.saving (c : CostedTransition U a u E hr db p z R P b)
    (h : Prefix a u db (2*rotStep (pauliR a) 1+1)) :
    saveOps U a u db p z h ≤ 256*pauliR a*(2*m+1)*fieldWork U := by
  have hx := (c.save h).1
  rw [Nat.mul_assoc]
  apply sum_bound
  intro j
  rw [Nat.succ_mul (2*m), two_mul m, Nat.add_mul m]
  exact Nat.add_le_add (Nat.add_le_add
    (sum_bound fun i => (hx _ (.estimate i)).machine.2.1)
    (sum_bound fun i => (hx _ (.field i)).machine.2.1)) (hx _ .scalar).machine.2.1

def classifyOps (u : ℕ) (P : Fin m → PauliString n) (p : Fin m → RatPair)
    {V : ℕ} (hv : 0 < V) (ys : Fin V → Fin n → Qubit × Qubit)
    (x y : Fin V → QubitVec m) :=
  ∑ i, let q := tally hv (P i) ys
       let t := vote u (fun l => x l i)
       let v := vote u (fun l => y l i)
       tallyWork n V + guardWork (p i) q + 2*voteWork u V +
         passedWork (p i) q t v + signWork t

theorem CostedTransition.classify (c : CostedTransition U a u E hr db p z R P b)
    (ys : Fin (pauliV a E) → Fin n → Qubit × Qubit)
    (x y : Fin (pauliV a E) → QubitVec m) :
    classifyOps u db.P_pos p (le_max_left 1 _) ys x y ≤ 6*m*guardBudget U := by
  rw [Nat.mul_comm 6, Nat.mul_assoc]
  apply sum_bound
  intro i
  obtain ⟨hg,hp,hs⟩ := c.decisions i ys (fun l => x l i) (fun l => y l i)
  have ht := c.tally
  have hv := c.votes
  dsimp only
  omega

theorem CostedTransition.total_ops (c : CostedTransition U a u E hr db p z R P b)
    (h : ∀ j : Fin (2*rotStep (pauliR a) 1+1), Prefix a u db j.val)
    (pick : ∀ j : Fin (2*rotStep (pauliR a) 1+1), Fin (count a j.val) →
      ∀ g, Fin (db.circ g).L_mix)
    (last : Prefix a u db (2*rotStep (pauliR a) 1+1))
    (ys : Fin (pauliV a E) → Fin n → Qubit × Qubit)
    (x y : Fin (pauliV a E) → QubitVec m)
    (tr : Fin (pauliV a E) → Fin (build a u hr db p z last).1.L_mix)
    (vr br : Fin (pauliV a E) → Fin (build a u hr db p z last).2.L_mix)
    (s : Fin (pauliV a E) → Fin (2^m)) (q : Fin (pauliV a E) → Fin (2^b)) :
    let cc := build a u hr db p z last
    (∑ j, ∑ l, shotOps U a u db p z R P b j (h j) (pick j l)) +
      saveOps U a u db p z last +
      (∑ k, (trainReadoutWork cc.1 R P b (fieldBits U) (tr k) +
        verifReadoutWork cc.2 R P b (fieldBits U) (vr k) +
        bellCompareWork cc.2 R P b (fieldBits U) (br k) (s k) (q k))) +
      classifyOps u db.P_pos p (le_max_left 1 _) ys x y ≤ transitionBudget U := by
  intro cc
  refine le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (c.path h pick) (c.saving last)) ?_) (c.classify ys x y)) c.total
  obtain ⟨_,ht,hv,hb⟩ := c.save last
  rw [Nat.mul_comm 3, Nat.mul_assoc]
  refine sum_bound (N := pauliV a E) (C := 3*pulseBudget (fieldBits U)) (f := fun k =>
    trainReadoutWork cc.1 R P b (fieldBits U) (tr k) +
    verifReadoutWork cc.2 R P b (fieldBits U) (vr k) +
    bellCompareWork cc.2 R P b (fieldBits U) (br k) (s k) (q k)) ?_
  intro k
  exact (Nat.add_le_add (Nat.add_le_add (ht (tr k)) (hv (vr k)))
    (hb (br k) (s k) (q k))).trans (by omega)

end
end WUP.PauliTomography.UniformPair
