import WUP.FermionicPool.Table3GroupTrace
import WUP.FermionicPool.Table3AdaptiveBind
import WUP.FermionicPool.Table3Structural

noncomputable section
namespace WUP.FermionicPool
open WUP.Foundations CostedBatchProtocol
open scoped Classical
set_option maxHeartbeats 1500000

/-- Explicit adaptive composition. Classical nodes retain their computed
    result and charge. The work ledger of an ideal schedule is never read. -/
inductive Table3Controller (n B : ℕ) : Type → Type 1 where
  | raw {A : Type} (P : CostedBatchProtocol (QubitVec n) A B)
      (h : IsExecutedShotTree P) : Table3Controller n B A
  | bits {A : Type} (c : BitComp A) : Table3Controller n B A
  | ram {R L W : ℕ} (p : SRamProg R L W) (hp : sramMaxCoins p = 0)
      (s : SRamState R L W) : Table3Controller n B (SRamState R L W)
  | bind {A C : Type} (P : Table3Controller n B A)
      (K : A → Table3Controller n B C) : Table3Controller n B C

def Table3Controller.erase {n B : ℕ} : {A : Type} → Table3Controller n B A →
    CostedBatchProtocol (QubitVec n) A B
  | _, .raw P _ => P
  | _, .bits c => .halt c.val c.steps 0
  | _, .ram p _ s => (realizedDetRAM n B p).toCosted s
  | _, .bind P K => costedBind P.erase (fun a => (K a).erase)

namespace Table3Schedule
/-- Insert an actual computation at entry and keep the same budget by
using the unused part of the head-shot bound. -/
private theorem generatedSound {n B D p N M b R L W : ℕ} {A : Type}
    (Q : RealizedProtocol n B R L W) (st : SRamState R L W)
    (K : SRamState R L W → CostedBatchProtocol (QubitVec n) A B)
    (I : AdaptiveBatchProtocol (QubitVec n) A B)
    (hN : 1 ≤ N)
    (hcost : Q.worstGates + (Q.worstBitOps + b) ≤ realizedShotWorkCap n D M p)
    (hK : ∀ s (t : (K s).Transcript),
      transcriptWork t ≤ (N-1) * realizedShotWorkCap n D M p + 0)
    (h : ShotTreeSound D p N M 0 (costedBind (Q.toCosted st) K) I) :
    ShotTreeSound D p N M 0 (addEntryCost b 0 (costedBind (Q.toCosted st) K)) I := by
  obtain ⟨hp, hc, hq, ho, _, he⟩ := h
  refine ⟨pureEntry b hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [addEntryCost_transcriptCopies]
    exact hc _
  · intro t
    rw [addEntryCost_transcriptPeakQubits, Nat.zero_max]
    exact hq _
  · intro t
    rw [addEntryCost_transcriptOracleCalls]
    exact ho _
  · intro t
    rw [addEntryCost_transcriptWork]
    have head : ∀ τ : (Q.toCosted st).Transcript,
        transcriptWork τ ≤ Q.worstGates + Q.worstBitOps := by
      intro τ
      unfold transcriptWork
      rw [Q.toCosted_transcriptOracleCalls_eq_zero st τ, add_zero]
      exact Nat.add_le_add (Q.toCosted_transcriptGates_le st τ)
        (Q.toCosted_transcriptBitOps_le st τ)
    refine (Nat.add_le_add_left (costedBind_transcriptWork_le _ _ head hK _) b).trans ?_
    have hr : (N-1) * realizedShotWorkCap n D M p + realizedShotWorkCap n D M p =
        N * realizedShotWorkCap n D M p := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hN]
    omega
  · intro ρ E inst
    generalize costedBind (Q.toCosted st) K = P at he ⊢
    cases P <;> exact he ρ E

theorem strictShotTree_exists (lib : PureShotLibrary)
    {n : ℕ} {H : FermionicObjective n} {Out : Type} {B : ℕ}
    (S : Table3Schedule H Out B) (p : ℕ) (hp : 1 ≤ p) :
    ∃ P : CostedBatchProtocol (QubitVec n) Out B, ∀ {N M : ℕ}, S.Bounded N M 0 →
      IsExecutedShotTree P ∧
      ShotTreeSound (Fintype.card H.ι) p N M 0 P S.toIdeal := by
  induction S with
  | halt out b =>
    refine ⟨.halt out 0 0, ?_⟩
    intro N M _
    exact ⟨.halt _, shotTreeSound_halt out le_rfl⟩
  | groupStep h1 i hi G hcomm next ih =>
    let init := (groupInit H i hi G p).val
    obtain ⟨Q, dec, hs, hd, hc, hq, hg, _, hgen, htv⟩ := lib.groupShot h1 H i hi G hcomm hp
    have hb := (Nat.le_add_right Q.worstBitOps (groupInit H i hi G p).steps).trans hgen
    choose C hC using ih
    refine ⟨generatedShot H i hi G p Q (fun st => C (dec st)), ?_⟩
    intro N M ⟨hN, hM, hn⟩
    refine ⟨.generated H i hi G p Q hs hd _ (fun st => (hC (dec st) (hn _)).1), ?_⟩
    refine generatedSound (b := (groupInit H i hi G p).steps) Q init (fun st => C (dec st)) _
      hN ?_ (fun s => (hC (dec s) (hn _)).2.2.2.2.2.1) ?_
    · unfold realizedShotWorkCap
      exact Nat.add_le_add (by rw [hg]; omega) (hgen.trans (realizedShotBitOpsCap_mono_obs hM))
    refine shotTreeSound_step h1 (card_shiftedGroup_pos H i hi) (shiftedGroupPOVM H i hi G hcomm)
      (fun y => (next y).toIdeal) Q init dec C hs hd hc ?_ ?_ ?_ (by decide) hN (fun y => (hC y (hn y)).2)
    · rw [hq]; exact by simpa only [one_mul] using Nat.mul_le_mul_right n h1
    · unfold realizedShotWorkCap
      exact Nat.add_le_add (by rw [hg]; omega) (hb.trans (realizedShotBitOpsCap_mono_obs hM))
    · intro ρ
      unfold shotSlack
      refine (htv ρ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  | bellStep h2 i hi L next ih =>
    obtain ⟨mem, W, Q, init, dec, hs, hd, hc, hq, hg, _, hb, htv⟩ := lib.bellShot h2 H i hi L hp
    choose C hC using ih
    refine ⟨costedBind (Q.toCosted init) (fun st => C (dec st)), ?_⟩
    intro N M ⟨hN, hM, hn⟩
    refine ⟨.bind Q init hs hd _ (fun st => (hC (dec st) (hn _)).1), ?_⟩
    refine shotTreeSound_step h2 (card_shiftedBell_pos H i hi) (shiftedBellPOVM H i hi L)
      (fun y => (next y).toIdeal) Q init dec C hs hd hc ?_ ?_ ?_ (by decide) hN (fun y => (hC y (hn y)).2)
    · rw [hq]; exact Nat.mul_le_mul_right n h2
    · unfold realizedShotWorkCap
      exact Nat.add_le_add (by rw [hg]; omega) (hb.trans (realizedShotBitOpsCap_mono_obs hM))
    · intro ρ
      unfold shotSlack
      refine (htv ρ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]
  | matchStep h1 hlam next ih =>
    obtain ⟨mem, W, Q, init, dec, hs, hd, hc, hq, hg, _, hb, htv⟩ := lib.matchShot h1 H hlam hp
    choose C hC using ih
    refine ⟨costedBind (Q.toCosted init) (fun st => C (dec st)), ?_⟩
    intro N M ⟨hN, hM, hn⟩
    refine ⟨.bind Q init hs hd _ (fun st => (hC (dec st) (hn _)).1), ?_⟩
    haveI : Nonempty H.ι := (objectiveTermDist H hlam).nonempty
    refine shotTreeSound_step h1 (Fintype.card_pos) (randomMatchingPOVM H hlam)
      (fun y => (next y).toIdeal) Q init dec C hs hd hc ?_ ?_ ?_ (by decide) hN (fun y => (hC y (hn y)).2)
    · rw [hq]; exact by simpa only [one_mul] using Nat.mul_le_mul_right n h1
    · unfold realizedShotWorkCap
      exact Nat.add_le_add (by rw [hg]; omega) (hb.trans (realizedShotBitOpsCap_mono_obs hM))
    · intro ρ
      unfold shotSlack
      refine (htv ρ).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card H.ι)]



variable {n B p N M T N' M' T' : ℕ} {H : FermionicObjective n}
    {A Out : Type} {S : Table3Schedule H A B}

/-- Controller with event accuracy, work, copy, oracle and peak bounds.
    As with BitComp, the implementation of each map must be inspected for
    nontrivial computation. Free projections alone do not implement it. -/
def Executed (S : Table3Schedule H A B) (p N M T : ℕ) : Prop :=
  ∃ P : Table3Controller n B A,
    ShotTreeSound (Fintype.card H.ι) p N M T P.erase S.toIdeal


theorem Executed.raw (hp : 1 ≤ p) (hb : S.Bounded N M 0) : S.Executed p N M 0 := by
  obtain ⟨P,h⟩ := strictShotTree_exists pureShotLibrary S p hp
  exact ⟨.raw P (h hb).1, (h hb).2⟩

theorem Executed.mono (h : S.Executed p N M T) (hn : N ≤ N') (hm : M ≤ M') (ht : T ≤ T') :
    S.Executed p N' M' T' := by
  obtain ⟨P,hP⟩ := h
  exact ⟨P,hP.mono hn hm ht⟩

theorem Executed.halt (x : A) (b : ℕ) : (Table3Schedule.halt x b : Table3Schedule H A B).Executed p N M T :=
  ⟨.bits (.pure x), shotTreeSound_halt x (Nat.zero_le _)⟩

theorem Executed.bind (h : S.Executed p N M T) {K : A → Table3Schedule H Out B}
    (hk : ∀ a, (K a).Executed p N' M' T') :
    (schedBind S K).Executed p (N+N') (max M M') (T+T') := by
  obtain ⟨P,hP⟩ := h
  unfold Executed at hk
  choose Q hQ using hk
  refine ⟨.bind P Q, ?_⟩
  rw [schedBind_toIdeal]
  exact hP.bind (K := fun a => (Q a).erase) (J := fun a => (K a).toIdeal) hQ

theorem Executed.map (h : S.Executed p N M T) {g : A → Out}
    (f : A → BitComp Out) (hf : ∀ a, (f a).val = g a)
    (hb : ∀ a, (f a).steps ≤ T') (post : ℕ) :
    (schedMap g post S).Executed p N M (T+T') := by
  have hk : ∀ a, (Table3Schedule.halt (g a) post : Table3Schedule H Out B).Executed p 0 M T' := by
    intro a
    rw [← hf a]
    exact ⟨.bits (f a),shotTreeSound_halt _ (hb a)⟩
  simpa only [schedMap, Nat.add_zero, max_self] using
    h.bind (K := fun a => .halt (g a) post) hk

/-- Static wiring of outputs. The function must be a projection or relabeling. -/
theorem Executed.mapWire (h : S.Executed p N M T) (g : A → Out) (post : ℕ) :
    (schedMap g post S).Executed p N M T :=
  h.map (g := g) (T' := 0) (fun a => .pure (g a)) (fun _ => rfl) (fun _ => le_rfl) post

theorem Executed.seqFin {k : ℕ} {L : Fin k → Table3Schedule H A B}
    (hs : ∀ i, (L i).Executed p N M T) :
    (schedSeqFin L).Executed p (k*N) M (k*T) := by
  induction k with
  | zero => rw [schedSeqFin]; exact .halt _ _
  | succ k ih =>
    rw [schedSeqFin]
    have hh := ih (L := fun j => L j.succ) (fun j => hs j.succ)
    simpa only [Nat.succ_mul, max_self, Nat.add_comm] using
      (hs 0).bind (K := fun a => schedMap (Fin.cons (α := fun _ => A) a) 0
        (schedSeqFin (fun j => L j.succ))) (fun a => hh.mapWire _ _)

theorem Executed.prependRAM {R L W p₀ : ℕ} (S : Table3Schedule H A B)
    (prog : SRamProg R L W) (hp : sramMaxCoins prog = 0) (init : SRamState R L W)
    (decode : SRamState R L W → Out) (K : Out → Table3Schedule H A B)
    (hf : K (decode (sramFinalState prog (fun _ => false) init)) = S)
    (hb : sramWorstBitOps prog ≤ T') (hk : ∀ a, (K a).Executed p₀ N M T) :
    S.Executed p₀ N M (T'+T) := by
  let P : Table3Controller n B (SRamState R L W) := .ram prog hp init
  have hr : ShotTreeSound (Fintype.card H.ι) p₀ 0 M T' P.erase
      (.halt (sramFinalState prog (fun _ => false) init)) := by
    obtain ⟨_,_,_,_,_,_,h⟩ := realizedDetRAM_spec n B prog hp
    change ShotTreeSound _ _ _ _ _ ((realizedDetRAM n B prog).toCosted init) _
    rw [h]
    exact shotTreeSound_halt _ ((sramBitOps_le_worst prog _ _).trans hb)
  unfold Executed at hk
  choose Q hQ using hk
  rw [← hf]
  refine ⟨.bind P (fun s => Q (decode s)), ?_⟩
  have h := hr.bind (K := fun s => (Q (decode s)).erase)
    (J := fun s => (K (decode s)).toIdeal) (fun s => hQ (decode s))
  rw [zero_add, max_self, protocolBind] at h
  exact h

theorem Executed.seqFinSum {k : ℕ} (L : Fin k → Table3Schedule H A B)
    (Ns Ts : Fin k → ℕ) (hs : ∀ i, (L i).Executed p (Ns i) M (Ts i)) :
    (schedSeqFin L).Executed p (∑ i, Ns i) M (∑ i, Ts i) := by
  induction k with
  | zero => rw [schedSeqFin]; exact .halt _ _
  | succ k ih =>
    rw [schedSeqFin, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hh := ih (fun j => L j.succ) (fun j => Ns j.succ)
      (fun j => Ts j.succ) (fun j => hs j.succ)
    simpa only [max_self] using
      (hs 0).bind (K := fun a => schedMap (Fin.cons (α := fun _ => A) a) 0
        (schedSeqFin (fun j => L j.succ))) (fun a => hh.mapWire _ _)

theorem Executed.prependBits (S : Table3Schedule H A B) (c : BitComp Out)
    (K : Out → Table3Schedule H A B) (hf : K c.val = S)
    (hb : c.steps ≤ T') (hk : ∀ a, (K a).Executed p N M T) :
    S.Executed p N M (T'+T) := by
  let P : Table3Controller n B Out := .bits c
  have hr : ShotTreeSound (Fintype.card H.ι) p 0 M T' P.erase (.halt c.val) :=
    shotTreeSound_halt _ hb
  unfold Executed at hk
  choose Q hQ using hk
  rw [← hf]
  refine ⟨.bind P Q, ?_⟩
  have h := hr.bind (K := fun s => (Q s).erase) (J := fun s => (K s).toIdeal) hQ
  rw [zero_add, max_self, protocolBind] at h
  exact h

end Table3Schedule
end WUP.FermionicPool
