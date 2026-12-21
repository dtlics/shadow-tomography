import WUP.GeneralTomography.StructuralFiniteRetainedRun
import WUP.GeneralTomography.StructuralFiniteRetainedCT
import WUP.GeneralTomography.StructuralFiniteRetainedCounts
import WUP.GeneralTomography.StructuralSynthesisBudget

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations WUP.BlockEncoding SynthesisWork
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def pulseGateCap (V : ℕ) :=
  2^16 * V * V * (V + V + V + ⌈finiteConstC * (4:ℝ)^finitePolyDeg⌉₊ * V^finitePolyDeg)

def pulseEmitWidth (V : ℕ) := 2 * (pulseGateCap V + 32*(V+2)) + 4

def pulseLoadCost {q : ℕ} (V : ℕ) (word : List (CliffordTGate q)) :=
  sramWorstBitOps (sramEmitStaticCircuit (M_mem:=pulseGateCap V+1)
    (W:=pulseEmitWidth V) 0 word (0:Fin 3) 1 2)

def pulseTableCost (V m : ℕ) :=
  sramWorstBitOps ((taylorWeightTable m).compile (cacheRegs V) (cacheMem V) (cacheWidth V)) +
  massWork (cacheRegs V) (cacheMem V) (cacheWidth V) 2 (2+2^h7QLen m) (h7QLen m)

/-- Includes expanded word emission, so all repeated gates incur storage costs. -/
def finitePulseWorkCap (V : ℕ) :=
  let D := 2*(V+2)
  let W := pulseEmitWidth V
  D*((cacheRegs V+1)*unitCap V) + D*(2*((2*D+2)*unitCap V)) +
    (V * retainedUnitCap V V + prepCap V) +
    (pulseGateCap V * (2*(4*W)+(pulseGateCap V+1+W)) + 4*W) + RetainedSynth.skCap V

variable {m a d p r G Bctrl L V : ℕ} {δ : ℝ}

def PulseTableReady (V m num den : ℕ) : Prop :=
  (∀ (cs : ℕ → Bool) (st : SRamState (cacheRegs V+1) (cacheMem V) (cacheWidth V)),
    (st.readMemNat 0).val = num → (st.readMemNat 1).val = den →
    let prog := (taylorWeightTable m).compile (cacheRegs V) (cacheMem V) (cacheWidth V)
    ∀ v, ((sramFinalState prog cs st).readMemNat (2 + qubitVecToNat v)).val =
      taylorPrepWeight m num den v) ∧
  num < 2^cacheWidth V ∧ den < 2^cacheWidth V ∧
  MassReady (cacheRegs V) (cacheMem V) (cacheWidth V) 2 (taylorPrepWeight m num den)

def FinitePulseReady (p r G Bctrl L : ℕ) (δ : ℝ) (V : ℕ)
    (word : List (CliffordTGate (h7Total m a d))) : Prop :=
  word = [] ∨
  ∃ (num den : ℕ) (w : List (CliffordTGate (h6Total (h7QLen m) m a d)))
    (U : RetainedMat (a+d)) (t : ℕ),
    0 < num ∧ 0 < den ∧ Nat.clog 2 (den*r) ≤ L ∧
    word = finiteSim p num den r w ∧
    FiniteTrace p Bctrl G δ
      (ctrlEmbeddedMat (h6En (h7QLen m) m a d) (h6ShDataEmb (h7QLen m) m a d) U) w t ∧
    (∃ plan : RetainedPlan Bctrl (h6Total (h7QLen m) m a d),
      plan.word p = w ∧ plan.work p ≤ t) ∧
    PulseTableReady V m num (den*r) ∧
    word.length ≤ pulseGateCap V ∧ h7Total m a d < 2 ^ sramGateWireBits (pulseEmitWidth V) ∧
    (∀ g ∈ word, decodeCliffordTGate (pulseEmitWidth V) (h7Total m a d)
        (encodeCliffordTGate (pulseEmitWidth V) g) = some g) ∧
    pulseTableCost V m + (t + prepWork p (taylorPrepWeight m num (den*r))) +
      pulseLoadCost V word + retainedCTSetup p ≤ finitePulseWorkCap V

private lemma pulseTable_bounds {num den : ℕ}
    (hmV : m ≤ V) (hn : num ≤ den) (hd : Nat.clog 2 den ≤ V)
    (ht : Nat.log 2 (∑ v, taylorPrepWeight m num den v) ≤ 1 + m * (Nat.clog 2 den + Nat.clog 2 m)) :
    PulseTableReady V m num den ∧
    pulseTableCost V m ≤ 2*(V+2)*((cacheRegs V+1)*unitCap V) +
      2*(V+2)*(2*((2*(2*(V+2))+2)*unitCap V)) := by
  have he := h7QLen_pow_le m
  have hq : 2^h7QLen m ≤ 2*(V+2) := by omega
  have hR : taylorPrepRegs m ≤ cacheRegs V := by
    unfold taylorPrepRegs cacheRegs
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hmV 1) 2)).trans (by omega)
  have hB : 2 + 2^h7QLen m ≤ cacheMem V := by unfold cacheMem; omega
  have hW : cacheBits V * taylorPrepRegs m ≤ cacheWidth V :=
    (Nat.mul_le_mul_left _ hR).trans (by unfold cacheWidth; omega)
  have hb : 0 < cacheBits V := by unfold cacheBits; omega
  have hbit : cacheBits V ≤ cacheWidth V := by
    have hh : 1 ≤ cacheRegs V := by unfold cacheRegs; omega
    have := Nat.mul_le_mul_left (cacheBits V) hh
    unfold cacheWidth; omega
  have hm : m+2 < 2^cacheBits V := lt_of_le_of_lt (by unfold cacheBits; omega) Nat.lt_two_pow_self
  have hv : den < 2^cacheBits V :=
    (Nat.le_pow_clog one_lt_two den).trans_lt
      (Nat.pow_lt_pow_right one_lt_two (by unfold cacheBits; omega))
  have hu := hn.trans_lt hv
  have hmem : cacheMem V < 2^cacheWidth V :=
    lt_of_le_of_lt (by unfold cacheWidth; omega) Nat.lt_two_pow_self
  have hcl : Nat.clog 2 m ≤ V :=
    ((Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le).trans hmV
  have hT : 1 + m * (Nat.clog 2 den + Nat.clog 2 m) ≤ 1 + V*(V*V+V) :=
    Nat.add_le_add_left (Nat.mul_le_mul hmV (Nat.add_le_add
      (hd.trans (by nlinarith : V ≤ V*V)) hcl)) _
  constructor
  · refine ⟨?_, hu.trans_le (Nat.pow_le_pow_right (by decide) hbit),
      hv.trans_le (Nat.pow_le_pow_right (by decide) hbit),
      massReady_of_bounds _ ((ht.trans hT).trans_lt (by unfold cacheWidth; omega))
        (by unfold cacheMem; omega) hmem (by unfold cacheRegs; omega)⟩
    intro cs st h0 h1 prog v
    obtain ⟨_,hrun,hget⟩ := taylorWeightTable_runs m (fun i => (st.readMemNat i).val)
      hR hB hb hm (by simpa only [h0] using hu) (by simpa only [h1] using hv) hW
    have h := hrun.compile_spec hmem cs st (fun _ _ => rfl)
    have hh := qubitVecToNat_lt v
    exact (h _ (by omega : 2+qubitVecToNat v < cacheMem V)).trans
      (by simpa only [h0,h1] using hget v)
  · obtain ⟨_,hrun,_⟩ := taylorWeightTable_runs m (fun i => if i = 0 then num else den)
      hR hB hb hm (by simpa using hu) (by simpa using hv) hW
    refine (Nat.add_le_add hrun.compile_cost.2 (massWork_le _ _ _ _ _ _)).trans ?_
    have hunit := unitCap_le V
    have hcells : (taylorWeightTable m).cells ≤ 2*(V+2) := hq
    gcongr

private lemma pulse_clog (n : ℕ) : Nat.clog 2 n ≤ n :=
  (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le

private lemma pulseLoad_le {q : ℕ} {word : List (CliffordTGate q)}
    (hlen : word.length ≤ pulseGateCap V) :
    pulseLoadCost V word ≤
      pulseGateCap V * (2*(4*pulseEmitWidth V)+(pulseGateCap V+1+pulseEmitWidth V)) +
        4*pulseEmitWidth V := by
  have hw : max 1 (pulseEmitWidth V) = pulseEmitWidth V := by
    unfold pulseEmitWidth; omega
  have hc := pulse_clog (pulseGateCap V+1)
  unfold pulseLoadCost
  rw [sramEmitStaticCircuit_worstBitOps]
  simp only [sramAluCost, sramWordWidth, sramMemOpCost, sramAddrWidth, hw]
  exact Nat.add_le_add_right (Nat.mul_le_mul hlen (by omega)) _

theorem FiniteRetainedGenerated.ready {word : List (CliffordTGate (h7Total m a d))}
    (hgen : FiniteRetainedGenerated (m:=m) (a:=a) (d:=d) p r G Bctrl L δ word)
    {V : ℕ} (hp : 1 ≤ p) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hpV : p ≤ V) (hrV : r ≤ V) (hmV : m ≤ V) (haV : a ≤ V) (hgV : G ≤ V)
    (hbV : Bctrl ≤ V) (hlV : L ≤ V) (hdV : d ≤ V) :
    FinitePulseReady (m:=m) (a:=a) (d:=d) p r G Bctrl L δ V word := by
  rcases hgen with he | ⟨num,den,w,U,t,hnum,hden,hdenL,hx,he,htrace,hcost⟩
  · exact Or.inl he
  have hdenV := hdenL.trans hlV
  have hxrat : |(-(num:ℝ) / den) / (r : ℝ)| = (num:ℝ) / ((den*r:ℕ):ℝ) := by
    rw [neg_div, neg_div, abs_neg, abs_of_pos (by positivity), div_div, Nat.cast_mul]
  have hn : num ≤ den*r := by
    rw [hxrat] at hx
    have hn' : (num:ℝ) ≤ ((den*r:ℕ):ℝ) := by
      rw [div_le_iff₀ (by positivity : 0 < ((den*r:ℕ):ℝ))] at hx
      linarith [show (0:ℝ) < ((den*r:ℕ):ℝ) by positivity]
    exact_mod_cast hn'
  obtain ⟨_, _, _, hT⟩ := taylorPrepWeight_spec m num (den*r) (by positivity) hxrat hx
  obtain ⟨hready,htab⟩ := pulseTable_bounds hmV hn hdenV hT
  have hgate : unconditionalFiniteSynthSpec.gateCount 2 p ≤
      ⌈finiteConstC * (4:ℝ)^finitePolyDeg⌉₊ * V^finitePolyDeg := by
    change finiteGateCount 2 p ≤ _
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow]
    refine (finiteGateCount_poly 2 p hp).trans ?_
    have hc := finiteConstC_pos
    refine mul_le_mul ?_ (by gcongr) (by positivity) (by positivity)
    norm_num
    exact Nat.le_ceil _
  have hlen : word.length ≤ pulseGateCap V := by
    rw [he]
    have hsim : (finiteSim p num den r w).length ≤
        retainedSimGates unconditionalFiniteSynthSpec p r m a G :=
      finiteSim_length_le p hp num den r w G htrace.spec.1
    refine (hsim.trans (retainedSimGates_le _ _ _ _ _ _ hm)).trans ?_
    unfold pulseGateCap
    gcongr
  have hwire : h7Total m a d < 2^sramGateWireBits (pulseEmitWidth V) := by
    apply lt_of_le_of_lt _ Nat.lt_two_pow_self
    rw [h7Total_eq, h7AncCount_formula]
    have hq : h7QLen m ≤ m+2 := pulse_clog _
    have hc : counterBits m ≤ m+1 := pulse_clog _
    unfold sramGateWireBits pulseEmitWidth
    omega
  refine Or.inr ⟨num,den,w,U,t,hnum,hden,hdenL,he,htrace,htrace.run,hready,hlen,hwire,
    fun g _ => decodeCliffordTGate_encodeCliffordTGate (by unfold pulseEmitWidth; omega) hwire.le g,?_⟩
  have hsetup : retainedCTSetup p ≤ RetainedSynth.skCap V := by
    refine (retainedCTSetup_le p hp).trans ?_
    unfold RetainedSynth.skCap
    gcongr
  refine Nat.add_le_add ?_ hsetup
  refine Nat.add_le_add (Nat.add_le_add htab (hcost.trans ?_)) (pulseLoad_le hlen)
  have hunit : retainedUnitCap p Bctrl ≤ retainedUnitCap V V := by
    unfold retainedUnitCap RetainedSynth.skCap
    gcongr
  refine Nat.add_le_add (Nat.mul_le_mul hgV hunit) (prepCap_le hp hpV ?_ ?_)
  · have := h7QLen_pow_le m; omega
  · have hL : L ≤ V*V := hlV.trans (Nat.le_mul_of_pos_right _ (hp.trans hpV))
    have hc := (pulse_clog m).trans hmV
    have := Nat.mul_le_mul hmV (Nat.add_le_add hL hc)
    omega

end WUP.GeneralTomography

