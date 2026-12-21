import WUP.PauliTomography.StructuralE4Polynomial
import WUP.PauliTomography.StructuralMain1Poly
import WUP.PauliTomography.StructuralRunCert
import WUP.PauliTomography.StructuralPauliOverhead
import WUP.PauliTomography.StructuralPauliCompiler
import WUP.PauliTomography.StructuralPauliSpec
import WUP.PauliTomography.StructuralOutputRows
import WUP.StructuralMedian
import WUP.Foundations.StructuralResetAPI
import WUP.PauliTomography.StructuralMain1AndE4Core

/-!
# Rank-sensitive Pauli tomography on structural reset protocols

A bounded reset tree implements each approximating run. The compiler emits
a finite branching controller, and every terminal branch writes the output
in a common rational encoding. The rows are independent under iid input.
A charged RAM program takes the median in each column, and clipping the
decoded word preserves the estimation guarantee.

The polynomial work bounds count executed operations on every branch,
including impossible records. They do not account for uniform generation
or total description size of the branching controller.
-/

noncomputable section

namespace WUP.PauliTomography

open BigOperators Matrix MeasureTheory Set WUP.Foundations WUP.InfoGain WUP.WeakMeasurement
  WUP.FeedbackInfo WUP.GeneralTomography
open scoped ComplexOrder Kronecker HermitianMat RealInnerProductSpace Matrix.Norms.L2Operator

def detTrotterCount (D α : ℝ) : ℕ := max 1 (Nat.ceil (D ^ 2 / α))

def detSynthesisBits (R s : ℕ) (α : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.logb 2 (2 * (R : ℝ) * (s : ℝ) / α)))

theorem detPrecision_spec (D : ℝ) {α : ℝ} (hα : 0 < α) {s : ℕ} (hs : 1 ≤ s) :
    let R := detTrotterCount D α
    let p := detSynthesisBits R s α
    1 ≤ R ∧ 1 ≤ p ∧ D ^ 2 / (2 * (R : ℝ)) ≤ α / 2 ∧
      (R : ℝ) * (s : ℝ) * (2 : ℝ) ^ (-(p : ℝ)) ≤ α / 2 := by
  intro R p
  have hR : 1 ≤ R := Nat.le_max_left _ _
  have hR' : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  refine ⟨hR, Nat.le_max_left _ _, ?_, ?_⟩
  · have h : D ^ 2 / α ≤ (R : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_max_right _ _))
    rw [div_le_iff₀ hα] at h
    rw [div_le_iff₀ (by positivity)]
    linarith only [h]
  · have h : Real.logb 2 (2 * (R : ℝ) * (s : ℝ) / α) ≤ (p : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_max_right _ _))
    have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hpow := (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp h
    rw [div_le_iff₀ hα] at hpow
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    linarith only [hpow]

/-- Apply the approximation budget before confidence amplification. -/
theorem detPauliAmplify {n M : ℕ} (hM : 2 ≤ M) (P : Fin M → PauliString n)
    {ε δ C_run : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hCrun_pos : 0 < C_run) (C_s : ℕ)
    (singleProt ideal : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2) :
    let d₀ := (pauliCommMatrix P).rank / 2
    let labelSet : Finset (PauliString n) := (Finset.univ.image P).erase (pauliId n)
    let L := labelSet.card
    let M₀ := max 2 L
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    let Fδ : ℕ := 1 + Nat.ceil (Real.logb 2 (1 / δ))
    let kMed : ℕ := (Fδ / prm.J) / 2 + 1
    let b : ℕ := 2 * kMed + 1
    let prot := protoMap (fun (xs : Fin b → Fin M → ℝ) (i : Fin M) =>
      realMedian (fun r : Fin b => xs r i)) (protoRepeat b singleProt)
    ((C_s : ℝ) ≤
      C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) →
    (∀ ρ : MState (QubitVec n), ProtoOutTVLe id singleProt ideal
      (AdaptiveBatchProtocol.iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))))) →
    (∀ ρ : MState (QubitVec n), probEvent (ideal.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))|) ≤
        4 * (2 : ℝ) ^ (-(8 * (prm.J : ℤ)))) →
    (b : ℝ) ≤ 6 * paperLog (1/δ) ∧ (((b*C_s : ℕ) : ℝ) ≤
      52 * C_run * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ)) ∧
    ∀ ρ : MState (QubitVec n), 1 - δ ≤ probEvent (prot.transcriptLaw (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  intro d₀ labelSet L M₀ prm Fδ kMed b prot hCs_le htv hideal
  have hJ1 : 1 ≤ prm.J := by
    rw [prm.hJ_eq]; exact Nat.one_le_pow _ 4 (by norm_num)
  have hL_le_M : L ≤ M := by
    calc L ≤ (Finset.univ.image P).card := Finset.card_le_card (Finset.erase_subset _ _)
      _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
      _ = M := Fintype.card_fin M
  have hM₀_le_M : M₀ ≤ M := max_le hM hL_le_M
  have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h1_div_δ_ge2 : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ0]; linarith
  have hM_div_δ_ge4 : (4 : ℝ) ≤ (M : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]; nlinarith
  have hpLog_ge1 : 1 ≤ paperLog ((M : ℝ) / δ) := paperLog_ge_one _
  have hlogb_M_le : Real.logb 2 (M : ℝ) ≤ paperLog ((M : ℝ) / δ) :=
    (Real.logb_le_logb_of_le one_lt_two (by positivity) (show (M : ℝ) ≤ (M : ℝ) / δ by rw [le_div_iff₀ hδ0]; nlinarith)).trans
      (logb_two_le_paperLog _)
  have hlogb_invδ_le : Real.logb 2 (1 / δ) ≤ paperLog ((M : ℝ) / δ) :=
    (Real.logb_le_logb_of_le one_lt_two (by positivity) (show 1 / δ ≤ (M : ℝ) / δ by rw [div_le_div_iff₀ hδ0 hδ0]; nlinarith)).trans
      (logb_two_le_paperLog _)
  have hJ_bound : (prm.J : ℝ) ≤ 16 * paperLog ((M : ℝ) / δ) := by
    have h2M : 2 * (prm.M₀ : ℝ) + 2 ≤ 4 * (M : ℝ) := by
      have h1 : (prm.M₀ : ℝ) ≤ (M : ℝ) := by rw [prm.hM₀_eq]; exact_mod_cast max_le hM hM₀_le_M
      linarith
    have hlb : Real.logb 2 (2 * (prm.M₀ : ℝ) + 2) ≤ 4 * paperLog ((M : ℝ) / δ) := by
      calc Real.logb 2 (2 * (prm.M₀ : ℝ) + 2)
          ≤ Real.logb 2 (4 * (M : ℝ)) := Real.logb_le_logb_of_le one_lt_two (by positivity) h2M
        _ = Real.logb 2 4 + Real.logb 2 (M : ℝ) := Real.logb_mul (by norm_num) (by positivity)
        _ = 2 + Real.logb 2 (M : ℝ) := by
            congr 1; rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one one_lt_two]; norm_num
        _ ≤ 4 * paperLog ((M : ℝ) / δ) := by linarith
    linarith [prm.hJ_lt]
  have hFδ_bound : (Fδ : ℝ) ≤ 4 * paperLog ((M : ℝ) / δ) := by
    have hlt : (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) < Real.logb 2 (1 / δ) + 1 :=
      Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (by linarith))
    dsimp only [Fδ]; push_cast; linarith
  constructor
  · have hb_nat : b ≤ Fδ + 3 := by
      have hd := Nat.div_le_self Fδ prm.J
      dsimp only [b,kMed]
      omega
    have hceil := Nat.ceil_lt_add_one
      (Real.logb_nonneg one_lt_two (show (1:ℝ) ≤ 1/δ by linarith))
    have hr : (b : ℝ) ≤ 1 + (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) + 3 := by
      exact_mod_cast hb_nat
    linarith only [hceil,hr,logb_two_le_paperLog (1/δ),paperLog_ge_one (1/δ)]
  constructor
  · have hpl_pos : 0 < paperLog (2 + (d₀ : ℝ)) := paperLog_pos _
    have hbJ_le : (b : ℝ) * (prm.J : ℝ) ≤ 52 * paperLog ((M : ℝ) / δ) := by
      have hb_nat : b ≤ Fδ / prm.J + 3 := by dsimp only [b, kMed]; omega
      have hmul : b * prm.J ≤ (Fδ / prm.J) * prm.J + 3 * prm.J := by
        calc b * prm.J ≤ (Fδ / prm.J + 3) * prm.J := Nat.mul_le_mul_right _ hb_nat
          _ = (Fδ / prm.J) * prm.J + 3 * prm.J := by ring
      have hnat : b * prm.J ≤ 3 * prm.J + Fδ := by
        have := Nat.div_mul_le_self Fδ prm.J; omega
      have hr : (b : ℝ) * (prm.J : ℝ) ≤ 3 * (prm.J : ℝ) + (Fδ : ℝ) := by exact_mod_cast hnat
      linarith
    have hfac_nn : 0 ≤ C_run * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) := by positivity
    calc ((b*C_s : ℕ) : ℝ) = (b : ℝ) * (C_s : ℝ) := Nat.cast_mul _ _
      _ ≤ (b : ℝ) * (C_run * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hCs_le (Nat.cast_nonneg b)
      _ = (C_run * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ))) * ((b : ℝ) * (prm.J : ℝ)) := by ring
      _ ≤ (C_run * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ))) * (52 * paperLog ((M : ℝ) / δ)) :=
          mul_le_mul_of_nonneg_left hbJ_le hfac_nn
      _ = 52 * C_run * ε⁻¹ ^ 4 * paperLog (2 + (d₀ : ℝ)) * paperLog ((M : ℝ) / δ) := by ring
  · intro ρ
    let truth : Fin M → ℝ := fun i => ρ.exp_val (pauliHerm (P i))
    have hsingle_out : probEvent (AdaptiveBatchProtocol.transcriptLaw singleProt (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) ≤
        5 * (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) :=
      ((htv ρ).probEvent_le (fun est : Fin M → ℝ => ∃ i : Fin M, ε < |est i - truth i|)).trans
        ((add_le_add (hideal ρ) (le_refl _)).trans (by linarith only))
    have hamp := (pauli_median_amplification hJ1 hδ0 hδ1
      (AdaptiveBatchProtocol.transcriptLaw singleProt (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => AdaptiveBatchProtocol.transcriptOut τ) truth hsingle_out).2.2
    have hbad_lt : probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) < δ := by
      dsimp only [prot]
      rw [protoMap_probEvent_out (E := fun est : Fin M → ℝ => ∃ i : Fin M, ε < |est i - truth i|),
        protoRepeat_probEvent_out b singleProt (AdaptiveBatchProtocol.iidSupply ρ)
          (fun xs => ∃ i : Fin M, ε < |realMedian (fun r : Fin b => xs r i) - truth i|)]
      exact hamp
    have hcompl := probEvent_compl (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
      (fun τ => ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - truth i| ≤ ε)
    have hnot_eq : probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
        (fun τ => ¬ ∀ i : Fin M, |AdaptiveBatchProtocol.transcriptOut τ i - truth i| ≤ ε) =
        probEvent (AdaptiveBatchProtocol.transcriptLaw prot (AdaptiveBatchProtocol.iidSupply ρ))
          (fun τ => ∃ i : Fin M, ε < |AdaptiveBatchProtocol.transcriptOut τ i - truth i|) := by
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le]
    rw [hnot_eq] at hcompl
    linarith

section Rows
variable {d S A C : Type} [Fintype d] [DecidableEq d] {B : ℕ}

/-- Change decoding on all reachable transcripts. -/
lemma ProtoOutTVLe.mapOutput {proj : S → A} {newProj : S → C} {f : A → C}
    {P : AdaptiveBatchProtocol d S B} {Q : AdaptiveBatchProtocol d A B}
    {supply : AdaptiveBatchProtocol.BatchSupply d B} {η : ℝ}
    (htv : ProtoOutTVLe proj P Q supply η)
    (h : ∀ τ : P.Transcript, newProj (AdaptiveBatchProtocol.transcriptOut τ) =
      f (proj (AdaptiveBatchProtocol.transcriptOut τ))) :
    ProtoOutTVLe newProj P (WUP.PauliTomography.protoMap f Q) supply η := by
  intro g hg₀ hg₁
  rw [protoMap_probExpect_out (h := g)]
  have hfun : (fun τ : P.Transcript => g (newProj (AdaptiveBatchProtocol.transcriptOut τ))) =
      (fun τ => g (f (proj (AdaptiveBatchProtocol.transcriptOut τ)))) :=
    funext fun τ => congrArg g (h τ)
  rw [hfun]
  exact htv (fun x => g (f x)) (fun x => hg₀ _) (fun x => hg₁ _)

def detStoreRows (run : ℕ → S → AdaptiveBatchProtocol d S B) (st : S) :
    ℕ → AdaptiveBatchProtocol d S B
  | 0 => .halt st
  | j + 1 => protoBind (detStoreRows run st j) (run j)


theorem detStoreRows_exact (run : ℕ → S → AdaptiveBatchProtocol d S B)
    (st : S) (getRow : ℕ → S → A) (Q : AdaptiveBatchProtocol d A B)
    (supply : AdaptiveBatchProtocol.BatchSupply d B) (b : ℕ)
    (hsingle : ∀ j < b, ∀ s, ProtoOutTVLe (getRow j) (run j s) Q supply 0)
    (hkeep : ∀ j < b, ∀ s, ∀ τ : (run j s).Transcript, ∀ i < j,
      getRow i (AdaptiveBatchProtocol.transcriptOut τ) = getRow i s) :
    ProtoOutTVLe (fun s (i : Fin b) => getRow i.val s)
      (detStoreRows run st b) (protoRepeat b Q) supply 0 := by
  induction b with
  | zero =>
    intro g _ _
    change |probExpect ((AdaptiveBatchProtocol.halt st).transcriptLaw supply)
          (fun τ => g (fun i : Fin 0 => getRow i.val (AdaptiveBatchProtocol.transcriptOut τ))) -
        probExpect ((AdaptiveBatchProtocol.halt Fin.elim0).transcriptLaw supply)
          (fun τ => g (AdaptiveBatchProtocol.transcriptOut τ))| ≤ 0
    rw [halt_probExpect st supply (fun s => g (fun i => getRow i.val s)),
      halt_probExpect Fin.elim0 supply g]
    have h : (fun i : Fin 0 => getRow i.val st) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [h, sub_self, abs_zero]
  | succ b ih =>
    have hi := ih (fun j hj => hsingle j (by omega)) (fun j hj => hkeep j (by omega))
    rw [detStoreRows]
    change ProtoOutTVLe _ _ (protoBind (protoRepeat b Q)
      (fun pref => protoMap (fun last => Fin.snoc (α := fun _ => A) pref last) Q)) supply 0
    refine (ProtoOutTVLe.protoBind (ε₂ := 0) hi (fun τ => ?_)).mono (by norm_num)
    refine (hsingle b (Nat.lt_succ_self _) (AdaptiveBatchProtocol.transcriptOut τ)).mapOutput ?_
    intro τ'
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      exact hkeep b (Nat.lt_succ_self _) _ τ' j.val j.isLt

end Rows


section ResetRows
open RealizedResetProtocol
variable {n R N W M : ℕ}

def detResetRows (run : ℕ → RealizedResetProtocol n 2 R N W) :
    ℕ → RealizedResetProtocol n 2 R N W
  | 0 => .halt
  | j+1 => (detResetRows run j).compose (run j)

lemma detResetRows_eq (run : ℕ → RealizedResetProtocol n 2 R N W)
    (st : SRamState R N W) (b : ℕ) :
    (detResetRows run b).toAdaptive st =
      detStoreRows (fun j => (run j).toAdaptive) st b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [detResetRows, toAdaptive_compose, batchBind_eq_protoBind, ih, detStoreRows]

lemma detResetRows_cost (run : ℕ → RealizedResetProtocol n 2 R N W) (b C G L A : ℕ)
    (hc : ∀ j < b, (run j).worstCopies ≤ C ∧ (run j).worstGates ≤ G ∧
      (run j).worstPeakQubits ≤ L ∧ (run j).worstBitOps ≤ A) :
    let P := detResetRows run b
    P.worstCopies ≤ b*C ∧ P.worstGates ≤ b*G ∧ P.worstPeakQubits ≤ L ∧
      P.worstBitOps ≤ b*A := by
  induction b with
  | zero =>
    simp [detResetRows, worstCopies, worstGates, worstPeakQubits, worstBitOps]
  | succ b ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih (fun j hj => hc j (by omega))
    obtain ⟨a1,a2,a3,a4⟩ := hc b (by omega)
    simp only [detResetRows, worstCopies_compose, worstGates_compose,
      worstPeakQubits_compose, worstBitOps_compose, Nat.succ_mul]
    exact ⟨Nat.add_le_add h1 a1, Nat.add_le_add h2 a2, max_le h3 a3, Nat.add_le_add h4 a4⟩

def detReadRow (M base : ℕ) (f : Fin (2^W) → ℝ) (r : ℕ) (st : SRamState R N W) :
    Fin M → ℝ := fun i => f (st.readMemNat (base+r*M+i.val))

def detResetMedian (run : ℕ → RealizedResetProtocol n 2 R N W)
    (k M base : ℕ) (hR : 8 ≤ R) : RealizedResetProtocol n 2 R N W :=
  (detResetRows run (2*k+1)).compose (.runSRam (sramMedianRows k M base hR) .halt)

end ResetRows


section Median
open RealizedResetProtocol
variable {n R N W M k base : ℕ}

theorem detResetMedian_exact (run : ℕ → RealizedResetProtocol n 2 R N W)
    (st : SRamState R N W) (hR : 8 ≤ R)
    (hmem : base + (2*k+1)*M ≤ N) (hN : N ≤ 2^W) (hw : 2*k+1 < 2^W)
    (f : Fin (2^W) → ℝ) (hf : StrictMono f)
    (Q : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2)
    (sup : AdaptiveBatchProtocol.BatchSupply (QubitVec n) 2)
    (hsingle : ∀ j < 2*k+1, ∀ s, ProtoOutTVLe (detReadRow M base f j)
      ((run j).toAdaptive s) Q sup 0)
    (hkeep : ∀ j < 2*k+1, ∀ s, ∀ τ : ((run j).toAdaptive s).Transcript, ∀ i < j,
      detReadRow M base f i (AdaptiveBatchProtocol.transcriptOut τ) = detReadRow M base f i s) :
    ProtoOutTVLe (detReadRow M base f 0)
      ((detResetMedian run k M base hR).toAdaptive st)
      (protoMap (fun (xs : Fin (2*k+1) → Fin M → ℝ) i =>
        realMedian (fun r => xs r i)) (protoRepeat (2*k+1) Q)) sup 0 := by
  have hrows := detStoreRows_exact (fun j => (run j).toAdaptive) st
    (detReadRow M base f) Q sup (2*k+1) hsingle hkeep
  rw [detResetMedian, toAdaptive_compose, batchBind_eq_protoBind, detResetRows_eq]
  unfold protoMap
  refine (ProtoOutTVLe.protoBind (ε₂ := 0) hrows (fun τ => ?_)).mono (by norm_num)
  rw [toAdaptive_runSRam_eq _ (sramMedianRows_maxCoins hR)]
  intro g _ _
  rw [halt_probExpect (f := fun s => g (detReadRow M base f 0 s)), halt_probExpect (f := g)]
  have he := funext (sramMedianRows_correct hR hmem hN hw (fun _ => false)
    (AdaptiveBatchProtocol.transcriptOut τ) f hf)
  apply le_of_eq
  rw [abs_eq_zero, sub_eq_zero]
  apply congrArg g
  funext i
  simpa only [detReadRow, Nat.zero_mul, Nat.add_zero, sramFinalState] using congrFun he i


theorem detResetMedian_cost (run : ℕ → RealizedResetProtocol n 2 R N W)
    (hR : 8 ≤ R) (k M base C G L A : ℕ)
    (hc : ∀ j < 2*k+1, (run j).worstCopies ≤ C ∧ (run j).worstGates ≤ G ∧
      (run j).worstPeakQubits ≤ L ∧ (run j).worstBitOps ≤ A) :
    let P := detResetMedian run k M base hR
    P.worstCopies ≤ (2*k+1)*C ∧ P.worstGates ≤ (2*k+1)*G ∧ P.worstPeakQubits ≤ L ∧
      P.worstBitOps ≤ (2*k+1)*A + M*(2*k+1)^2*(64*sramMemOpCost N W) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := detResetRows_cost run _ C G L A hc
  simp only [detResetMedian, worstCopies_compose, worstGates_compose,
    worstPeakQubits_compose, worstBitOps_compose, worstCopies, worstGates, worstPeakQubits,
    worstBitOps, Nat.add_zero, Nat.max_zero]
  exact ⟨h₁,h₂,h₃,Nat.add_le_add h₄ (sramMedianRows_cost hR)⟩

end Median


section RowRealization
open RealizedResetProtocol AdaptiveBatchProtocol
variable {n N W M C G L D den : ℕ}

def detRowBits (M D N W : ℕ) := M*(9*sramMemOpCost N W) + D * resetTreeUnit N W

theorem detRealizeOneRow (Q : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2)
    (cert : ResetTreeCert Q C G L D) (hd : 0 < den) (hdw : 2*den < 2^W)
    (hrat : ∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧
      transcriptOut τ i = (z:ℝ) / (den:ℝ))
    (r : ℕ) (hb : D+r*M+M ≤ N) (hN : N ≤ 2^W) :
    ∃ P : RealizedResetProtocol n 2 8 N W,
      (P.worstCopies ≤ C ∧ P.worstGates ≤ G ∧ P.worstPeakQubits ≤ L ∧
        P.worstBitOps ≤ detRowBits M D N W) ∧
      (∀ s ρ, ProtoOutTVLe (detReadRow M D (rowDecode den) r)
        (P.toAdaptive s) Q (iidSupply ρ) 0) ∧
      ∀ s, ∀ τ : (P.toAdaptive s).Transcript, ∀ i < r,
        detReadRow M D (rowDecode den) i (transcriptOut τ) =
        detReadRow M D (rowDecode den) i s := by
  obtain ⟨T, ht, hex⟩ := cert
  have hW : 1 ≤ W := by
    by_contra! h
    rw [show W = 0 by omega, pow_zero] at hdw
    omega
  let write : (Fin M → ℝ) → RealizedResetProtocol n 2 8 N W := fun x =>
    .runSRam (writeOutputRow (D+r*M) le_rfl (rowEncode W den x)) .halt
  let clip : (Fin M → ℝ) → Fin M → ℝ := fun x i => rowDecode den (rowEncode W den x i)


  have hw : ∀ x, (write x).worstCopies = 0 ∧ (write x).worstGates = 0 ∧
      (write x).worstPeakQubits = 0 ∧ (write x).worstBitOps ≤ M*(9*sramMemOpCost N W) ∧
      ∀ s, ∃ z, (write x).toAdaptive s = .halt z ∧
        detReadRow M D (rowDecode den) r z = clip x ∧
        ∀ j : ℕ, D ≤ j → j < D+r*M → z.readMemNat j = s.readMemNat j := by
    intro x
    refine ⟨rfl, rfl, rfl, ?_, fun s => ?_⟩
    · simpa only [write, worstBitOps, Nat.add_zero] using
        writeOutputRow_cost (N := N) (D+r*M) (le_refl 8) (rowEncode W den x)
    · refine ⟨sramFinalState (writeOutputRow (D+r*M) le_rfl (rowEncode W den x))
        (fun _ => false) s, toAdaptive_runSRam_eq _ (writeOutputRow_maxCoins _ _ _) s, ?_, ?_⟩
      · funext i
        exact congrArg (rowDecode den) (writeOutputRow_correct le_rfl _ hb hN _ s i)
      · exact fun j _ hj => writeOutputRow_preserve le_rfl _ hb hN _ s hj
  obtain ⟨P,hc,hg,hq,ha,hpres,he⟩ := compileResetFreshTree T ht
    (by decide : 1 ≤ 8) hW hN (by omega : D ≤ N) (by omega : D+r*M ≤ N)
    le_rfl write (detReadRow M D (rowDecode den) r) clip hw
  refine ⟨P,⟨hc,hg,hq,ha⟩,?_,?_⟩
  · intro s ρ f _ _
    rw [he s ρ f, hex]
    have hclip : ∀ τ : Q.Transcript, clip (transcriptOut τ) = transcriptOut τ :=
      fun τ => funext (rowDecode_encode hd hdw _ (hrat τ))
    simp only [Function.comp_apply, hclip, sub_self, abs_zero, le_refl]
  · intro s τ i hi
    funext a
    have him := Nat.mul_le_mul_right M hi
    rw [Nat.succ_mul] at him
    exact congrArg (rowDecode den)
      (hpres s τ (D+i*M+a.val) (by omega) (by omega))

end RowRealization

section TreeMedian
open RealizedResetProtocol AdaptiveBatchProtocol
variable {n N W M C G L D den k : ℕ}
theorem detTreeMedian (Q : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2)
    (cert : ResetTreeCert Q C G L D) (hd : 0 < den) (hdw : 2*den < 2^W)
    (hrat : ∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧
      transcriptOut τ i = (z:ℝ) / (den:ℝ))
    (hb : D+(2*k+1)*M ≤ N) (hN : N ≤ 2^W) (hw : 2*k+1 < 2^W) :
    ∃ P : RealizedResetProtocol n 2 8 N W,
      (P.worstCopies ≤ (2*k+1)*C ∧ P.worstGates ≤ (2*k+1)*G ∧ P.worstPeakQubits ≤ L ∧
        P.worstBitOps ≤ (2*k+1)*detRowBits M D N W + M*(2*k+1)^2*(64*sramMemOpCost N W)) ∧
      ∀ s ρ, ProtoOutTVLe (detReadRow M D (rowDecode den) 0)
        (P.toAdaptive s)
        (protoMap (fun (xs : Fin (2*k+1) → Fin M → ℝ) i =>
          realMedian (fun r => xs r i)) (protoRepeat (2*k+1) Q)) (iidSupply ρ) 0 := by
  have hrow (r : ℕ) (hr : r < 2*k+1) :=
    detRealizeOneRow Q cert hd hdw hrat r
      (show D+r*M+M ≤ N by
        have hm := Nat.mul_le_mul_right M (show r+1 ≤ 2*k+1 from hr)
        rw [Nat.succ_mul] at hm
        omega) hN
  let run := fun r => if h : r < 2*k+1 then (hrow r h).choose else .halt
  refine ⟨detResetMedian run k M D le_rfl,
    detResetMedian_cost run le_rfl k M D C G L (detRowBits M D N W) ?_, ?_⟩
  · intro j hj
    dsimp only [run]
    rw [dite_eq_left hj]
    exact (hrow j hj).choose_spec.1
  · intro s ρ
    refine detResetMedian_exact run s le_rfl hb hN hw _ (rowDecode_strictMono W hd) Q _ ?_ ?_
    · intro j hj
      dsimp only [run]
      rw [dite_eq_left hj]
      exact fun t => (hrow j hj).choose_spec.2.1 t ρ
    · intro j hj
      dsimp only [run]
      rw [dite_eq_left hj]
      exact (hrow j hj).choose_spec.2.2
end TreeMedian


theorem detClippedEstimate {n M N W D den : ℕ} (hd : 0 < den)
    (P : Fin M → PauliString n) (ρ : MState (QubitVec n))
    (s : SRamState 8 N W) (i : Fin M) :
    |readPauliEstimate M D den s i - ρ.exp_val (pauliHerm (P i))| ≤
      |detReadRow M D (rowDecode den) 0 s i - ρ.exp_val (pauliHerm (P i))| := by
  simp only [readPauliEstimate, detReadRow, rowDecode, Nat.zero_mul, Nat.add_zero]
  rcases le_total (s.readMemNat (D+i.val)).val (2*den) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  have hu : ρ.exp_val (pauliHerm (P i)) ≤ 1 := by
    refine (le_abs_self _).trans ((abs_exp_val_le_l2_opNorm _ _).trans ?_)
    rw [pauliHerm_mat]
    exact unitary_l2_opNorm_le_one (pauliMat_unitary (P i))
  have hden : (0 : ℝ) < den := by exact_mod_cast hd
  have he : (((2*den : ℕ) : ℝ) - (den:ℝ)) / (den:ℝ) = 1 := by
    rw [div_eq_iff hden.ne']
    push_cast
    ring
  rw [he, abs_of_nonneg (sub_nonneg.mpr hu)]
  refine le_trans (show _ ≤ _ from ?_) (le_abs_self _)
  have hv : (1:ℝ) ≤ (((s.readMemNat (D+i.val)).val : ℝ) - den) / den := by
    rw [le_div_iff₀ hden]
    have h' : ((2*den : ℕ) : ℝ) ≤ ((s.readMemNat (D+i.val)).val : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith only [h']
  linarith only [hv]


section Totals
open AdaptiveBatchProtocol
variable {n M N W C G L D den k : ℕ} {ε δ : ℝ}

theorem detTreeResult (P : Fin M → PauliString n)
    (Q : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2)
    (cert : ResetTreeCert Q C G L D) (hd : 0 < den) (hdw : 2*den < 2^W)
    (hrat : ∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧
      transcriptOut τ i = (z:ℝ) / (den:ℝ))
    (hb : D+(2*k+1)*M ≤ N) (hN : N ≤ 2^W) (hw : 2*k+1 < 2^W)
    (hacc : let ideal := protoMap (fun (xs : Fin (2*k+1) → Fin M → ℝ) i =>
          realMedian (fun r => xs r i)) (protoRepeat (2*k+1) Q)
      ∀ ρ : MState (QubitVec n), 1 - δ ≤ probEvent (ideal.transcriptLaw (iidSupply ρ))
        (fun τ => ∀ i : Fin M, |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))| ≤ ε)) :
    ∃ p : RealizedResetProtocol n 2 8 N W,
      p.worstCopies ≤ (2*k+1)*C ∧ p.worstPeakQubits ≤ L ∧
      p.worstGates + p.worstBitOps + W ≤
        (2*k+1)*G + ((2*k+1)*detRowBits M D N W + M*(2*k+1)^2*(64*sramMemOpCost N W)) + W ∧
      ∀ ρ : MState (QubitVec n), 1 - δ ≤ probEvent
        ((p.toAdaptive (sramInitState 8 N W (fun _ => sramZero W))).transcriptLaw
          (iidSupply ρ)) (fun τ =>
          ∀ i : Fin M, |readPauliEstimate M D den (transcriptOut τ) i -
            ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨p, ⟨hc,hg,hl,ha⟩, htv⟩ := detTreeMedian Q cert hd hdw hrat hb hN hw
  refine ⟨p,hc,hl,Nat.add_le_add_right (Nat.add_le_add hg ha) _, ?_⟩
  intro ρ
  let s := sramInitState 8 N W (fun _ => sramZero W)
  let E := fun x : Fin M → ℝ => ∀ i : Fin M, |x i - ρ.exp_val (pauliHerm (P i))| ≤ ε
  have h := htv s ρ (fun x => if E x then (1:ℝ) else 0)
    (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num)
  rw [← probEvent_eq_expect, ← probEvent_eq_expect, abs_nonpos_iff, sub_eq_zero] at h
  refine (hacc ρ).trans (h.symm.le.trans ?_)
  exact probEvent_mono _ fun τ hτ i => (detClippedEstimate hd P ρ _ i).trans (hτ i)
end Totals


lemma detDirect_copy_bound {M d L : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (prm : PairNoCapParams M d (min ε (1/2)))
    (hsmall : (L : ℝ) ≤ prm.a⁻¹ ^ 2) :
    let K := max 1 (Nat.ceil (40 * (prm.J : ℝ) / prm.a ^ 2))
    ((L * (K * 1) : ℕ) : ℝ) ≤ (41 * 65536) * ε⁻¹ ^ 4 * (prm.J : ℝ) *
      paperLog (2 + (d : ℝ)) := by
  intro K
  have ha := prm.ha_pos
  have hJ : (1:ℝ) ≤ prm.J := Nat.one_le_cast.mpr (by
    rw [prm.hJ_eq]
    exact Nat.one_le_pow _ 4 (by norm_num))
  have hmin : ε / 2 ≤ min ε (1 / 2) := le_min (by linarith) (by linarith)
  have hlow : ε / 16 ≤ prm.a := by linarith only [prm.ha_ge,hmin]
  have hupper : prm.a ≤ 1 := by linarith only [prm.ha_le,min_le_right ε (1/2:ℝ)]
  have hai : 1 ≤ prm.a⁻¹ := (one_le_inv₀ ha).mpr hupper
  have hainv : prm.a⁻¹ ≤ 16 * ε⁻¹ := by
    have h := inv_anti₀ (by positivity) hlow
    rw [inv_div, div_eq_mul_inv 16 ε] at h
    exact h
  have h4 := pow_le_pow_left₀ (inv_nonneg.mpr ha.le) hainv 4
  rw [mul_pow, show (16 : ℝ)^4 = 65536 by norm_num] at h4

  have hge : 1 ≤ (prm.J : ℝ) * prm.a⁻¹ ^ 2 :=
    one_le_mul_of_one_le_of_one_le hJ (one_le_pow₀ hai)
  have hK : (K:ℝ) ≤ 41 * (prm.J:ℝ) * prm.a⁻¹ ^ 2 := by
    dsimp only [K]
    rw [Nat.cast_max, Nat.cast_one]
    refine max_le (by linarith only [hge]) ?_
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 40 * (prm.J:ℝ) / prm.a ^ 2 by positivity)
    rw [div_eq_mul_inv, ← inv_pow] at hc ⊢
    linarith only [hc,hge]
  rw [Nat.mul_one, Nat.cast_mul]
  calc
    _ ≤ prm.a⁻¹ ^ 2 * (41 * (prm.J:ℝ) * prm.a⁻¹ ^ 2) :=
      mul_le_mul hsmall hK (by positivity) (by positivity)
    _ = 41 * prm.a⁻¹ ^ 4 * (prm.J:ℝ) := by ring
    _ ≤ 41 * (65536 * ε⁻¹ ^ 4) * (prm.J:ℝ) := by gcongr
    _ = 41 * 65536 * ε⁻¹ ^ 4 * (prm.J:ℝ) * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (paperLog_ge_one _) (by positivity)


open AdaptiveBatchProtocol

/-- The common single-run obligations are independent of the requested
confidence level. The implementation and ideal estimator may have different
transcript types. -/
def PauliTreeRun (live : ℕ → ℕ → ℕ) (C₀ A : ℝ) (d : ℕ) : Prop :=
  ∀ (n M : ℕ) (_ : 2 ≤ M) (P : Fin M → PauliString n) (ε : ℝ) (hε0 : 0 < ε) (_ : ε < 1),
    let d₀ := (pauliCommMatrix P).rank / 2
    let M₀ := max 2 ((Finset.univ.image P).erase (pauliId n)).card
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    ∃ (Q ideal : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2) (C G D den : ℕ),
      ResetTreeCert Q C G (live n M) D ∧
      0 < den ∧
      (∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧
        transcriptOut τ i = (z:ℝ) / (den:ℝ)) ∧
      ((G+D+den : ℕ) : ℝ) ≤ A * ((n:ℝ) + (M:ℝ) + ε⁻¹)^d ∧
      (C : ℝ) ≤ C₀ * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) ∧
      (∀ ρ, ProtoOutTVLe id Q ideal (iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))))) ∧
      (∀ ρ, probEvent (ideal.transcriptLaw (iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))|) ≤
          4 * (2 : ℝ) ^ (-(8 * (prm.J : ℤ))))


theorem PauliTreeRun.amplify {live : ℕ → ℕ → ℕ} {C₀ A : ℝ} {d : ℕ}
    (hrun : PauliTreeRun live C₀ A d) (hc₀ : 0 < C₀) (hA : 0 < A) :
    PauliResetGuarantee live := by
  obtain ⟨K,e,hK,hw⟩ := detPauliOverhead hA d
  refine ⟨52*C₀,e,K,by positivity,hK,?_⟩
  intro n M hM P ε δ hε0 hε1 hδ0 hδ1 d₀
  obtain ⟨Q,ideal,C,G,D,den,cert,hd,hrat,hwork,hcop,htv,hfail⟩ := hrun n M hM P ε hε0 hε1
  obtain ⟨hb,hcopy,hacc⟩ := detPauliAmplify hM P hε0 hδ0 hδ1 hc₀ C Q ideal hcop htv hfail
  let M₀ := max 2 ((Finset.univ.image P).erase (pauliId n)).card
  let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
    (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
  let k := ((1 + Nat.ceil (Real.logb 2 (1 / δ))) / prm.J) / 2 + 1
  let b := 2*k+1
  let N := D+b*M
  let W := N+2*den+b+1

  have hpow : W < 2^W := Nat.lt_two_pow_self
  have hdw : 2*den < 2^W := by omega
  have hN : N ≤ 2^W := by omega
  have hbw : b < 2^W := by omega
  have hmem : D+M ≤ N := by
    have := Nat.mul_le_mul_right M (show 1 ≤ b by omega)
    rw [one_mul] at this
    omega
  obtain ⟨p,hc,hl,ha,hfinal⟩ := detTreeResult (k := k) (ε := ε) (δ := δ) P Q
    cert hd hdw hrat le_rfl hN hbw hacc
  refine ⟨N,W,D,den,p,hd,hdw,hmem,hN,(Nat.cast_le.mpr hc).trans hcopy,
    hl,(Nat.cast_le.mpr ha).trans ?_,hfinal⟩
  exact hw n M G D den b ε δ hM hε0 hε1 hδ0 hδ1 hwork hb


lemma detMinStrength_exp {t : ℝ} (ht : 0 < t) :
    (2 : ℝ) ^ (-(Nat.ceil (Real.logb 2 (1/t)) : ℤ)) ≤ t := by
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (show 0 < 1/t by positivity)).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast, one_div] at h
  rw [one_div, _root_.zpow_neg, _root_.zpow_natCast]
  exact (inv_anti₀ (by positivity) h).trans_eq (inv_inv t)


/-- The rank-sensitive single run with its actual deterministic synthesis
and precision parameters exposed for subsequent controller refinements. -/
def PauliSelectedTreeRun (C₀ A : ℝ) (d : ℕ) : Prop :=
  ∀ (n M : ℕ) (hM : 2 ≤ M) (P : Fin M → PauliString n) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1),
    let d₀ := (pauliCommMatrix P).rank / 2
    let M₀ := max 2 ((Finset.univ.image P).erase (pauliId n)).card
    let prm := Classical.choice (exists_pairNoCapParams (show 2 ≤ M₀ by omega) d₀
      (lt_min hε0 (by norm_num : (0 : ℝ) < 1 / 2)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))
    ∃ (Q ideal : AdaptiveBatchProtocol (QubitVec n) (Fin M → ℝ) 2) (C G D den : ℕ),
      Q = detPauliRunProto uniformFiniteSynth1_of_finiteSK hM P ε hε0 hε1
        (detRunR hM P ε hε0 hε1) (detRunPSk hM P ε hε0 hε1) ∧
      den = detPauliOutDen hM P ε hε0 hε1 ∧
      ResetTreeCert Q C G (2*n) D ∧
      0 < den ∧
      (∀ τ : Q.Transcript, ∀ i, ∃ z : ℤ, z.natAbs ≤ den ∧
        transcriptOut τ i = (z:ℝ) / (den:ℝ)) ∧
      ((G+D+den : ℕ) : ℝ) ≤ A * ((n:ℝ) + (M:ℝ) + ε⁻¹)^d ∧
      (C : ℝ) ≤ C₀ * ε⁻¹ ^ 4 * (prm.J : ℝ) * paperLog (2 + (d₀ : ℝ)) ∧
      (∀ ρ, ProtoOutTVLe id Q ideal (iidSupply ρ) ((2 : ℝ) ^ (-(8 * (prm.J : ℤ))))) ∧
      (∀ ρ, probEvent (ideal.transcriptLaw (iidSupply ρ))
        (fun τ => ∃ i : Fin M, ε < |transcriptOut τ i - ρ.exp_val (pauliHerm (P i))|) ≤
          4 * (2 : ℝ) ^ (-(8 * (prm.J : ℤ))))


set_option maxHeartbeats 4000000 in
theorem thm_main_pauli_tree_selected :
    ∃ (K A : ℝ) (d : ℕ), 0 < K ∧ 0 < A ∧ PauliSelectedTreeRun K A d := by
  let synth := uniformFiniteSynth1_of_finiteSK
  obtain ⟨A,d,hA,hpoly⟩ := detRun_poly
  obtain ⟨C,hC,hideal⟩ := prop_pauli_run
  let K := max (41 * 65536) (detCSingle C)
  have hK : 0 < K := lt_of_lt_of_le (by norm_num : (0:ℝ) < 41 * 65536) (le_max_left _ _)
  refine ⟨K,A,d,hK,hA,?_⟩
  intro n M hM P ε hε0 hε1 d₀ M₀ prm
  let R := detRunR hM P ε hε0 hε1
  let p := detRunPSk hM P ε hε0 hε1
  let G := detRunGates hM P ε hε0 hε1
  let D := detRunDraws hM P ε hε0 hε1
  let den := detPauliOutDen hM P ε hε0 hε1
  let Q := detPauliRunProto synth hM P ε hε0 hε1 R p
  let ideal := pauliRunProto hM P ε hε0 hε1
  have hrat := detPauliRunProto_out_exact_rat synth hM P ε hε0 hε1 R p
  have hd := detPauliOutDen_pos hM P ε hε0 hε1
  have hwork := hpoly hM P ε hε0 hε1
  have hacc := (hideal hM P hε0 hε1).2
  have hlog := paperLog_pos (2 + (d₀:ℝ))
  have liftC {c : ℝ} (hc : c ≤ K) :
      c * ε⁻¹ ^ 4 * (prm.J:ℝ) * paperLog (2 + (d₀:ℝ)) ≤
      K * ε⁻¹ ^ 4 * (prm.J:ℝ) * paperLog (2 + (d₀:ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity)) (Nat.cast_nonneg _)) hlog.le
  by_cases hsmall : (M₀:ℝ) ≤ prm.a⁻¹ ^ 2
  · let L := ((Finset.univ.image P).erase (pauliId n)).card
    let kDir := max 1 (Nat.ceil (40 * (prm.J:ℝ) / prm.a ^ 2))
    have hL : (L : ℝ) ≤ prm.a⁻¹ ^ 2 :=
      (Nat.cast_le.mpr (le_max_right 2 L)).trans hsmall
    have heq : Q = ideal := by
      dsimp only [Q,ideal,detPauliRunProto,pauliRunProto]
      rw [dite_eq_left hsmall, dite_eq_left hsmall]
    have ht := detPauliRunProto_small_cert synth hM P hε0 hε1 R p hsmall
    refine ⟨Q,ideal,L*(kDir*1),G,D,den,rfl,rfl,?_,hd,hrat,hwork,
      (detDirect_copy_bound hε0 hε1 prm hL).trans (liftC (le_max_left _ _)),?_,hacc⟩
    · exact ht.mono le_rfl (Nat.le_add_right _ _) le_rfl (Nat.le_add_right _ _)
    · intro ρ
      rw [heq]
      exact (ProtoOutTVLe.refl _ _).mono (by positivity)
  · have hn := det_large_n hM P hε0 hε1 hsmall
    let k := (pauli_countsketch_width_le_two_n hn).choose_spec.choose
    have hk : 1 ≤ k := (pauli_countsketch_width_le_two_n hn).choose_spec.choose_spec.2.1
    let m := 2*M₀
    let t := pauliStartStrength ((2 ^ prm.hExp) ^ 2) m prm.a
    let L := pauliSlotCount m k (pauliC1 * prm.a)
    let T := 16 * prm.J / prm.ν
    let cap := T * (11 * pauliN prm.a * (2 ^ prm.hExp) ^ 3)
    let V := pauliV prm.a prm.J
    let mass : ℝ := 64 * (m:ℝ) * (pauliS prm.a:ℝ) * Real.sqrt (L:ℝ) / t + 2 * (m:ℝ)
    let α := (2 : ℝ) ^ (-(8 * (prm.J : ℤ))) / (2 * ((max 1 cap:ℕ) : ℝ) * (L : ℝ))
    have hm : 1 ≤ m := by dsimp only [m,M₀]; omega
    have hH : 1 ≤ (2 ^ prm.hExp) ^ 2 := Nat.one_le_pow 2 _ (Nat.one_le_pow _ 2 (by norm_num))
    have ht : 0 < t := (pauliStartStrength_spec hH hm prm.ha_pos).1
    have hL : 1 ≤ L := (pauliSlotCount_spec hk _).1
    have hα : 0 < α := by
      have hLpos : 0 < L := hL
      have hloop : 0 < max 1 cap := Nat.le_max_left _ _
      dsimp only [α]
      positivity
    have prec : 1 ≤ R ∧ 1 ≤ p ∧ mass^2 / (2 * (R:ℝ)) ≤ α/2 ∧
        (R:ℝ) * ((2*m:ℕ):ℝ) * (2:ℝ)^(-(p:ℝ)) ≤ α/2 := by
      dsimp only [R,p,detRunR,detRunPSk,detRunParams]
      rw [dite_eq_left hn]
      exact detPrecision_spec mass hα (show 1 ≤ 2*m by omega)
    obtain ⟨hR,hp,hD2,hsyn⟩ := prec
    have htcert := detPauliRunProto_large_cert synth hM P hε0 hε1 R p hR hp
      hsmall hn hD2 hsyn (detMinStrength_exp ht)
    have htv := (detPauliRunProto_copies_and_tv synth hM P hε0 hε1 hC R p hR hp
      hsmall hn hD2 hsyn).2.1
    refine ⟨Q,ideal,V*2+cap,G,D,den,rfl,rfl,?_,hd,hrat,hwork,
      (detPauliRunProto_cap_le hM P hε0 hε1 hC).trans (liftC (le_max_right _ _)),htv,hacc⟩
    refine htcert.mono le_rfl ?_ le_rfl ?_
    · dsimp only [G,detRunGates,detRunParams,R,p,detRunR,detRunPSk]
      rw [dite_eq_left hn]
      exact Nat.le_add_left _ _
    · dsimp only [D,detRunDraws,detRunParams]
      rw [dite_eq_left hn]
      exact Nat.le_add_left _ _


theorem thm_main_pauli_tree :
    ∃ (K A : ℝ) (d : ℕ), 0 < K ∧ 0 < A ∧ PauliTreeRun (fun n _ => 2*n) K A d := by
  obtain ⟨K,A,d,hK,hA,h⟩ := thm_main_pauli_tree_selected
  refine ⟨K,A,d,hK,hA,?_⟩
  intro n M hM P ε hε0 hε1
  obtain ⟨Q,ideal,C,G,D,den,_,_,rest⟩ := h n M hM P ε hε0 hε1
  exact ⟨Q,ideal,C,G,D,den,rest⟩

/-- Single-run tree for the empirical-square variant, including probe storage. -/
theorem prop_pair_nocap_tree :
    ∃ (K A : ℝ) (d : ℕ), 0 < K ∧ 0 < A ∧ PauliTreeRun (fun n M => 2*n+2*M) K A d := by
  let synth := uniformFiniteSynth1_of_finiteSK
  obtain ⟨A,d,hA,hpoly⟩ := detPairRun_poly synth
  obtain ⟨C,hC,hcopies⟩ := detPairRunCopies_le
  obtain ⟨_,_,hsingle⟩ := detPairRunProto_spec synth
  obtain ⟨_,_,hideal⟩ := prop_pair_run
  refine ⟨C,A,d,hC,hA,?_⟩
  intro n M hM P ε hε0 hε1 d₀ M₀ prm
  exact ⟨detPairRunProto synth hM P ε hε0 hε1, pairRunProto hM P ε hε0 hε1,
    detPairRunCopies hM P ε hε0 hε1, detPairRunGates synth hM P ε hε0 hε1,
    detPairRunDraws hM P ε hε0 hε1, detPairOutDen hM P ε hε0 hε1,
    detPairRunProto_reset synth hM P ε hε0 hε1, detPairOutDen_pos hM P ε hε0 hε1,
    detPairRunProto_out_exact_rat synth hM P ε hε0 hε1,
    hpoly n M hM P ε hε0 hε1, hcopies hM P hε0 hε1, (hsingle hM P hε0 hε1).2,
    fun ρ => ((hideal hM P hε0 hε1).2 ρ).le⟩


/-- The same resource bounds apply to every execution transcript, including
ones of probability zero. -/
theorem PauliResetGuarantee.transcripts {live : ℕ → ℕ → ℕ}
    (h : PauliResetGuarantee live) :
  ∃ (C : ℝ) (d : ℕ) (A : ℝ), 0 < C ∧ 0 < A ∧
    ∀ (n M : ℕ) (_ : 2 ≤ M) (P : Fin M → PauliString n)
      (ε δ : ℝ) (_ : 0 < ε) (_ : ε < 1) (_ : 0 < δ) (_ : δ < 1 / 2),
      let rankHalf := (pauliCommMatrix P).rank / 2
      ∃ (N W base D : ℕ) (p : RealizedResetProtocol n 2 8 N W),
        let q := p.toCosted (sramInitState 8 N W (fun _ => sramZero W))
        0 < D ∧ 2*D < 2^W ∧ base+M ≤ N ∧ N ≤ 2^W ∧
        (∀ τ : q.Transcript,
        (q.transcriptCopies τ : ℝ) ≤ C * ε⁻¹ ^ 4 * paperLog (2 + (rankHalf : ℝ)) * paperLog ((M : ℝ) / δ) ∧
        q.transcriptOracleCalls τ = 0 ∧
        q.transcriptPeakQubits τ ≤ live n M ∧
        ((q.transcriptWork τ + W : ℕ) : ℝ) ≤
          A * ((n : ℝ) + (M : ℝ) + ε⁻¹ + paperLog (1 / δ)) ^ d) ∧
        ∀ ρ : MState (QubitVec n), 1 - δ ≤ probEvent
          (q.toProtocol.transcriptLaw (iidSupply ρ)) (fun τ =>
            ∀ i : Fin M, |readPauliEstimate M base D (AdaptiveBatchProtocol.transcriptOut τ) i -
              ρ.exp_val (pauliHerm (P i))| ≤ ε) := by
  obtain ⟨C,d,A,hC,hA,hs⟩ := h
  refine ⟨C,d,A,hC,hA,?_⟩
  intro n M hM P ε δ he he' hd hd' rankHalf
  obtain ⟨N,W,base,D,p,hD,hDW,hmem,hN,hc,hl,hw,ha⟩ :=
    hs n M hM P ε δ he he' hd hd'
  refine ⟨N,W,base,D,p,hD,hDW,hmem,hN,?_,ha⟩
  intro τ
  have hzero := p.toCosted_transcriptOracleCalls_eq_zero _ τ
  refine ⟨(Nat.cast_le.mpr (p.toCosted_transcriptCopies_le _ τ)).trans hc,
    hzero,(p.toCosted_transcriptPeakQubits_le _ τ).trans hl,?_⟩
  rw [CostedBatchProtocol.transcriptWork, hzero, Nat.add_zero]
  exact (Nat.cast_le.mpr (Nat.add_le_add_right
    (Nat.add_le_add (p.toCosted_transcriptGates_le _ τ)
      (p.toCosted_transcriptBitOps_le _ τ)) W)).trans hw


/-- Main Theorem 1 in the structural reset model. The peak includes both data
and resettable probes. The copy bound uses half the binary commutation rank. -/
theorem thm_main_pauli_structural :
    PauliResetGuarantee (fun n _ => 2*n) := by
  obtain ⟨_,_,_,hK,hA,h⟩ := thm_main_pauli_tree
  exact h.amplify hK hA

/-- Proposition E.4 in the same execution model. The training step uses
2n+m qubits at m allocated positions (detPairTrainPOVM_cert), verification
uses n+m (detPairVerifPOVM_cert), and the routed expansion has m ≤ 2M. -/
theorem prop_pair_nocap_structural :
    PauliResetGuarantee (fun n M => 2*n+2*M) := by
  obtain ⟨_,_,_,hK,hA,h⟩ := prop_pair_nocap_tree
  exact h.amplify hK hA

end WUP.PauliTomography
