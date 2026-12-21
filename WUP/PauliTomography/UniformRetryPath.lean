import WUP.PauliTomography.UniformRetryCost

/-! # Accounting for the concrete controller programs along a voting path

The trace is parametrized by the votes. Each iteration runs the counter
machines to determine the next layout. Charge a full pair of subcalls per
quarter, even for an empty restriction. Quantum kernels and saved-circuit
processing have separate bounds.
-/
namespace WUP.PauliTomography.UniformRetry
open WUP.Foundations
variable {M L : ℕ}

def chargeGate (m : ℕ) (e : NatExpr) :=
  NatExpr.syntaxNodes (gate m e) + sramWorstBitOps (gate m e) +
    (2*m + gateBudget m + 1)*branchWidth m

def chargeRoute (m N : ℕ) (e : NatExpr) :=
  NatExpr.syntaxNodes (routeMachine m N e) + sramWorstBitOps (routeMachine m N e) +
    (N + routeRegs m + 1)*routeWidth m N

def tests (m : ℕ) :=
  chargeGate m (before (left (M:=m)) m) +
    chargeGate m (scan fun i : Fin m => .sub (.load (left i)) (.load (right i)))

def scatter (i : Fin M) (p : Bool) := voteRoute left right (addr (2*M)) i p
def merge (p : Bool) := voteMerge Bool.toNat (fun b => 2+b.toNat) p

def rowOps (i : Fin M) :=
  chargeGate M (pass left right i) + chargeGate M (miss left right i) +
    chargeRoute M (3*M) (scatter i true) + chargeRoute M (3*M) (scatter i false) +
    chargeRoute 0 4 (merge true) + chargeRoute 0 4 (merge false) +
    4 * chargeGate M (combine i)

def lookupOps (i : Fin M) :=
  2 * chargeRoute (2*M) (3*M) (firstBit left (addr M) i)

lemma tests_le {p : ℕ} (h : M ≤ p) : tests M ≤ 2*gatePrice p := by
  rw [two_mul]
  apply Nat.add_le_add
  · apply gate_price h
    have b := (before_bounds (a:=left (M:=M)) (N:=2*M) (by intro i; unfold left; omega)
      (packet_left ∅ (fun _ : Fin M => false)) M).2.1
    unfold gateBudget
    nlinarith
  · apply gate_price h
    have b := (scan_bounds
      (fun i : Fin M => .sub (.load (left i)) (.load (right i))) (fun _ => 0)
      (N:=2*M) (K:=3) (H:=0)
      (by intro i; simp [left,right,NatExpr.peak,NatExpr.eval,NatExpr.size,NatExpr.span];omega)).2.1
    unfold gateBudget
    nlinarith

lemma rowOps_le {p : ℕ} (h : M ≤ p) (i : Fin M) :
    rowOps i ≤ 10 * gatePrice p := by
  let f := fun _ : Fin (∅ : Finset (Fin M)).card => false
  have hb' := packet_right (∅ : Finset (Fin M)) f
  have ha' := packet_left (∅ : Finset (Fin M)) f
  have hc : Compact (packet (∅ : Finset (Fin M)) f) (addr (2*M) (m:=M)) f :=
    ⟨fun _ => packet_le _ _ _,fun j h => by simp at h⟩
  obtain ⟨_,_,hp,hq,_,_⟩ := pass_bounds ha' hb' (N:=3*M)
    (by intro j; unfold left; omega) (by intro j; unfold right; omega) i
  have hr : ∀ b, chargeRoute M (3*M) (scatter i b) ≤ gatePrice p := by
    intro b
    apply route_price h (by omega)
    exact (voteRoute_bounds ha' hb' hc (N:=3*M)
      (by intro j; unfold left; omega) (by intro j; unfold right; omega)
      (by intro j; unfold addr; omega) i b).1
  have hu : ∀ b, chargeRoute 0 4 (merge b) ≤ gatePrice p := by
    intro b
    apply route_price (Nat.zero_le p) (by omega)
    cases b <;> decide
  have a : chargeGate M (pass left right i) ≤ gatePrice p := gate_price h hp
  have b : chargeGate M (miss left right i) ≤ gatePrice p := gate_price h hq
  have c : chargeGate M (combine i) ≤ gatePrice p := gate_price h (combine_size i)
  have := hr true; have := hr false; have := hu true; have := hu false
  unfold rowOps
  omega

lemma lookupOps_le (i : Fin M) : lookupOps i ≤ 2*gatePrice (2*M) := by
  apply Nat.mul_le_mul_left
  apply route_price le_rfl (by omega)
  have h := (firstBit_bounds (r:=fun _ : Fin M => 0) (N:=3*M) (mem:=fun _ => 0)
    (by simp) left (addr M) (fun _ => rfl)
    (by intro j; unfold left; omega) (by intro j; unfold addr; omega)
    (fun _ => Nat.zero_le _) i).2.1
  unfold routeRegs
  omega

def nodeOps (M m : ℕ) :=
  tests m + (∑ i : Fin m, rowOps i) + (∑ i : Fin M, lookupOps i)

lemma nodeOps_le {m : ℕ} (h : m ≤ 2 * max 2 L) :
    nodeOps (max 2 L) m ≤ nodePrice L := by
  have hi := Finset.sum_le_sum (s:=Finset.univ) fun (i : Fin m) _ => rowOps_le h i
  have hj := Finset.sum_le_sum (s:=Finset.univ) fun (i : Fin (max 2 L)) _ => lookupOps_le i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hi hj
  have hm := hi.trans (Nat.mul_le_mul_right _ h)
  have ht := tests_le h
  unfold nodeOps nodePrice
  dsimp only
  nlinarith

def countOps (L ν T : ℕ) (i : Fin (max 2 L)) :=
  let M := max 2 L
  let N := 3 * M
  let W := controllerWidth L ν T
  let f := masked (N:=N) (W:=W) ν T (fun j => M+j.val) i i.val
  let g := advance (N:=N) (W:=W) (M+i.val) i.val (2*M+i.val)
  sramWorstBitOps f + sramWorstBitOps g + (N+32)*W +
    (NatExpr.syntaxNodes f + NatExpr.syntaxNodes g)

lemma countOps_le (L ν T : ℕ) :
    (∑ i, countOps L ν T i) ≤ max 2 L * votePrice L ν T := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun (i : Fin (max 2 L)) _ =>
    vote_price L ν T (fun j => max 2 L + j.val) i i.val (max 2 L + i.val) (2*max 2 L+i.val)
  simpa only [countOps,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using h

def pathOps (R T : ℕ) (active : Fin L → Bool) :
    (t : ℕ) → (Fin (max 2 L) → ℕ) → (Fin t → Fin L → Option Bool) → ℕ
  | 0, _, _ => 0
  | t+1, v, votes =>
    let m := ∑ i, runAlloc (2^R) T active v i
    (∑ i, countOps L (2^R) T i) + treeCalls R * nodeOps (max 2 L) m +
      pathOps R T active t (runUpdate (2^R) T active v (votes 0)) (fun i => votes i.succ)

theorem pathOps_le (R T : ℕ) (active : Fin L → Bool)
    (t : ℕ) (v : Fin (max 2 L) → ℕ) (votes : Fin t → Fin L → Option Bool)
    (hv : ∀ i, v i + t ≤ T) :
    pathOps R T active t v votes ≤ t * (max 2 L * votePrice L (2^R) T + treeCalls R * nodePrice L) := by
  induction t generalizing v with
  | zero => simp [pathOps]
  | succ t ih =>
    rw [pathOps,Nat.succ_mul,add_comm (t * _)]
    apply Nat.add_le_add
    · apply Nat.add_le_add (countOps_le _ _ _)
      apply Nat.mul_le_mul_left
      apply nodeOps_le
      rw [runAlloc_eq _ _ _ _ (by intro i; have := hv i; omega)]
      exact alloc_bound _ _ _
    · rw [runUpdate_eq _ _ _ _ hv]
      exact ih _ _ (update_bound active v (votes 0) hv)

theorem pathOps_bound (R T : ℕ) (active : Fin L → Bool)
    (votes : Fin T → Fin L → Option Bool) :
    pathOps R T active T (fun _ => 0) votes ≤ controllerBudget L R T :=
  (pathOps_le R T active T _ votes (by simp)).trans (control_work L R T)

open WUP.WeakMeasurement in
theorem drive_work (synth : UniformFiniteSynth1) {n L : ℕ}
    (labels : Fin L → PauliString n) (R aExp : ℕ) (k : ℕ) (hk : 1 ≤ k)
    (p : Fin L → RatPair) (active : Fin L → Bool) (R_trot p_sk p_bits T : ℕ) :
    let d := drive synth labels R aExp k hk p active R_trot p_sk p_bits T T (fun _ => 0)
    d = detPauliVotingLoopProto synth labels R aExp k hk p active R_trot p_sk p_bits T (fun _ => 0) ∧
    ∀ τ : AdaptiveBatchProtocol.Transcript d,
      pathOps R T active T (fun _ => 0) (AdaptiveBatchProtocol.transcriptOut τ) ≤
        controllerBudget L R T :=
  ⟨drive_from_zero _ _ _ _ _ _ _ _ _ _ _ _,fun _ => pathOps_bound _ _ _ _⟩

/-- Cold setup and all descendant invocations are priced separately. H may
bound the sum of the transition, grouping, readout and sign costs. -/
def outerBudget (L R T H : ℕ) :=
  controllerBudget L R T + T*(H + treeCalls R * H)

def childOps (H : ℕ) : ℕ → ℕ
  | 0 => H
  | r + 1 => 4*(2*childOps H r + 2*H)

theorem childOps_eq (R H : ℕ) : childOps H R = treeCalls R * H := by
  induction R with
  | zero => simp [childOps,treeCalls]
  | succ r ih => rw [childOps,treeCalls,ih]; ring

theorem outerBudget_le (R T H : ℕ) (active : Fin L → Bool)
    (votes : Fin T → Fin L → Option Bool) :
    pathOps R T active T (fun _ => 0) votes + T*(H+childOps H R) ≤ outerBudget L R T H := by
  rw [childOps_eq]
  exact Nat.add_le_add_right (pathOps_bound _ _ _ _) _

theorem outerBudget_poly : ∃ A d : ℕ, ∀ U L R T : ℕ, L ≤ U → 2^R ≤ U → T ≤ U →
    ∀ H, outerBudget L R T H ≤ A*(U+1)^d + U*(H+3*U^3*H) := by
  obtain ⟨A,d,h⟩ := controller_poly
  refine ⟨A,d,fun U L R T hl hr ht H => ?_⟩
  refine Nat.add_le_add (h U L R T hl hr ht) (Nat.mul_le_mul ht ?_)
  have htree := (Nat.le_add_right _ 2).trans (treeCalls_bound R)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right H
    (htree.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 3)))) _

end WUP.PauliTomography.UniformRetry
