import WUP.FermionicPool.Table3TieOrder

namespace WUP.FermionicPool
open WUP.Foundations

/-- Tracking original positions through the sort, including ties. -/
private def StableCells {M W K : ℕ} (fit : 3*K ≤ M) (s t : SRamState 11 M W) : Prop :=
  ∃ π : Equiv.Perm (Fin K), Table3TieOrder (table3Mag fit s) π ∧
    ∀ i : Fin K, table3Mag fit t i = table3Mag fit s (π i) ∧
      t.mem ⟨K+i.val, by omega⟩ = s.mem ⟨K+(π i).val, by omega⟩

private lemma stableRepeat {R M W : ℕ} (body : SRamProg R M W)
    (coins : ℕ → Bool) :
    ∀ (k : ℕ) (s : SRamState R M W),
      (execSRam (.repeatN (k + 1) body) coins s).1 =
      (execSRam body coins (execSRam (.repeatN k body) coins s).1).1
  | 0, s => by rw [execSRam_repeatN_succ, execSRam_repeatN_zero]; rfl
  | k + 1, s => by rw [execSRam_repeatN_succ, execSRam_repeatN_succ]; exact stableRepeat body coins k _

set_option maxHeartbeats 1500000 in
private lemma stableStep {M W K : ℕ} {fit : 3*K ≤ M}
    (hW : 1 ≤ W) (hM : M < 2^W) (coins : ℕ → Bool)
    (s t : SRamState 11 M W) (m : ℕ) (hm : m < K-1)
    (hi : (t.regs 0).val = m) (ho : (t.regs 8).val = 1) (hc : StableCells fit s t) :
    let u := (execSRam (sramKeyValSortStepProg 0 K 0 1 2 3 4 5 6 7 8) coins t).1
    (u.regs 0).val = m+1 ∧ (u.regs 8).val = 1 ∧ StableCells fit s u := by
  have regs : ([0,1,2,3,4,5,6,7,8] : List (Fin 11)).Nodup := by decide
  obtain ⟨hi',ho',hp,_,_⟩ := sramKeyValSortDesc_step_spec (len := K) (magBase := 0)
    (idBase := K) hW (by omega) (by omega) (by omega) hM (by omega) regs coins t m hm hi ho
  obtain ⟨π, ht, hπ⟩ := hc
  refine ⟨hi',ho',?_⟩
  let a : Fin K := ⟨m,by omega⟩
  let b : Fin K := ⟨m+1,by omega⟩
  by_cases hlt : (t.mem ⟨0+m, by omega⟩).val < (t.mem ⟨0+m+1, by omega⟩).val
  · simp only [hlt, decide_true, ite_true] at hp
    have hne : table3Mag fit s (π a) ≠ table3Mag fit s (π b) := by
      rw [← (hπ a).1, ← (hπ b).1]
      exact hlt.ne
    refine ⟨(Equiv.swap a b).trans π, ht.swap a b rfl hne, ?_⟩
    intro i
    exact ⟨(congrArg Fin.val (hp i).1).trans (hπ (Equiv.swap a b i)).1,
      (hp i).2.trans (hπ (Equiv.swap a b i)).2⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ite_false] at hp
    exact ⟨π, ht, fun i => ⟨(congrArg Fin.val (hp i).1).trans (hπ i).1,
      (hp i).2.trans (hπ i).2⟩⟩

set_option maxHeartbeats 1500000 in
private lemma stableSort {M W K : ℕ} {fit : 3*K ≤ M}
    (hW : 1 ≤ W) (hM : M < 2^W) (coins : ℕ → Bool)
    (s t : SRamState 11 M W) (hc : StableCells fit s t) :
    StableCells fit s (sramFinalState (sramKeyValSortDesc K 0 K 0 1 2 3 4 5 6 7 8) coins t) := by
  unfold sramKeyValSortDesc
  split
  · exact hc
  let step : SRamProg 11 M W := sramKeyValSortStepProg 0 K 0 1 2 3 4 5 6 7 8
  let pass : SRamProg 11 M W :=
    .seq (.instr (.loadConst 0 (sramZero W))) (.repeatN (K-1) step)
  let init := (execSRam (.instr (.loadConst 8 (sramWrap W 1))) coins t).1
  have inner (u : SRamState 11 M W) (ho : (u.regs 8).val = 1) (hu : StableCells fit s u) :
      ∀ m ≤ K-1,
        let v := (execSRam (.repeatN m step) coins
          (execSRam (.instr (.loadConst 0 (sramZero W))) coins u).1).1
        (v.regs 0).val = m ∧ (v.regs 8).val = 1 ∧ StableCells fit s v := by
    intro m
    induction m with
    | zero =>
      intro _
      dsimp only
      rw [execSRam_repeatN_zero]
      refine ⟨?_, ?_, hu⟩
      · simp [execSRam_instr, execSRamInstr, SRamState.setReg]
      · simp [execSRam_instr, execSRamInstr, SRamState.setReg, ho]
    | succ m ih =>
      intro hm
      obtain ⟨hi,ho',hc'⟩ := ih (by omega)
      dsimp only
      rw [stableRepeat]
      exact stableStep hW hM coins s _ m hm hi ho' hc'
  have outer : ∀ p : ℕ, let u := (execSRam (.repeatN p pass) coins init).1
      (u.regs 8).val = 1 ∧ StableCells fit s u := by
    intro p
    induction p with
    | zero =>
      dsimp only
      rw [execSRam_repeatN_zero]
      refine ⟨?_, hc⟩
      have hw : 0 < W := hW
      simp [init, execSRam_instr, execSRamInstr, SRamState.setReg, hw]
    | succ p ih =>
      dsimp only
      rw [stableRepeat]
      exact (inner _ ih.1 ih.2 (K-1) le_rfl).2
  exact (outer (K-1)).2

/-- Input-order flags, sorted records, and equality with the full stable
    merge sort used for the mathematical keepTopK operation. -/
def Table3StableThresholdResult {M W K : ℕ} (hfit : 3*K ≤ M) (d u v : ℕ)
    (s t : SRamState 11 M W) : Prop :=
  Table3ThresholdResult hfit d u v s t ∧
  ∃ π : Equiv.Perm (Fin K),
    (∀ i : Fin K, table3Mag hfit t i = table3Mag hfit s (π i) ∧
      t.mem ⟨K+i.val, by omega⟩ = s.mem ⟨K+(π i).val, by omega⟩) ∧
    List.ofFn π = (List.finRange K).mergeSort (fun i j =>
      decide (table3Mag hfit s j ≤ table3Mag hfit s i))

set_option maxHeartbeats 1200000 in
theorem table3StableThresholdSort_spec {M W K d u v : ℕ}
    (hfit : 3*K ≤ M) (hW : 1 ≤ W) (hM : M < 2^W)
    (hd : d < 2^W) (hu : u < 2^W) (hv : v < 2^W) (hud : u*d < 2^W)
    (s : SRamState 11 M W) (hm : ∀ i : Fin K, table3Mag hfit s i * v < 2^W)
    (coins : ℕ → Bool) :
    Table3StableThresholdResult hfit d u v s
      (sramFinalState (table3ThresholdSort M W K d u v) coins s) := by
  let t := sramFinalState (sramThresholdFilter K 0 (2*K) d u v 0 1 2 3 4 5 6 7 8 9 10) coins s
  let z := sramFinalState (sramKeyValSortDesc K 0 K 0 1 2 3 4 5 6 7 8) coins t
  change Table3StableThresholdResult hfit d u v s z
  have hregs : ([0,1,2,3,4,5,6,7,8,9,10] : List (Fin 11)).Nodup := by decide

  obtain ⟨hf, ht, hc⟩ := sramThresholdFilter_spec (K := K) (magBase := 0)
    (activeBase := 2*K) hW (by omega) (by omega) hM (by omega) hd hu hv hud hregs coins s hm

  have hbase := table3ThresholdSort_spec hfit hW hM hd hu hv hud s hm coins
  refine ⟨hbase, ?_⟩
  have hc0 : StableCells hfit s t := by
    refine ⟨Equiv.refl _, fun _ _ h _ => h, ?_⟩
    intro i
    exact ⟨congrArg Fin.val (ht ⟨0+i.val, by omega⟩ (by dsimp; omega)),
      ht ⟨K+i.val, by omega⟩ (by dsimp; omega)⟩
  obtain ⟨π, hties, hp⟩ := stableSort hW hM coins s t hc0
  obtain ⟨_, _, hs, _⟩ := hbase.2.2.2
  refine ⟨π, hp, hties.mergeSort ?_⟩
  intro i j hij
  rw [← (hp j).1, ← (hp i).1]
  exact hs i j hij

/-- One fixed zero-copy program works on all input arrays whose threshold
    cross-products fit in a word. The costed output is exact, with no sampling. -/
theorem realizedStableThresholdAndTopK_exists (n B : ℕ) {M W K d u v : ℕ}
    (hfit : 3*K ≤ M) (hW : 1 ≤ W) (hM : M < 2^W)
    (hd : d < 2^W) (hu : u < 2^W) (hv : v < 2^W) (hud : u*d < 2^W) :
    ∃ P : RealizedProtocol n B 11 M W,
      isPureCliffordStatic P ∧ (∀ s, AllExecutedCircuitsPureClifford P s) ∧
      P.worstCopies = 0 ∧ P.worstPeakQubits = 0 ∧ P.worstGates = 0 ∧
      P.worstBitOps ≤ table3ThresholdSortCost M W K ∧
      ∀ s, (∀ i : Fin K, table3Mag hfit s i * v < 2^W) →
        ∃ t cost, P.toCosted s = .halt t cost 0 ∧ cost ≤ P.worstBitOps ∧
          Table3StableThresholdResult hfit d u v s t := by
  let p := table3ThresholdSort M W K d u v
  obtain ⟨hc, hb⟩ := table3ThresholdSort_cost M W K d u v
  obtain ⟨hs, hdyn, hcop, hpeak, hg, he, hout⟩ := realizedDetRAM_spec n B p hc
  refine ⟨realizedDetRAM n B p, hs, hdyn, hcop, hpeak, hg, he.le.trans hb, ?_⟩
  intro s hm
  exact ⟨_, _, hout s, (sramBitOps_le_worst p _ s).trans he.ge,
    table3StableThresholdSort_spec hfit hW hM hd hu hv hud s hm _⟩


end WUP.FermionicPool

