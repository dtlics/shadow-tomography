import WUP.PauliTomography.StructuralPauliReset

/-! # Finite source for the CountSketch hash and conditional extra coin

The register machine reads measured counters from memory. Only dimensions and
precision enter its code. The recurrence is evaluated on integers in registers
and the final comparison uses a separate uniform bit word.
-/

namespace WUP.PauliTomography.ExtraCoin
open WUP.Foundations WUP.WeakMeasurement WUP.GeneralTomography
open scoped BigOperators

def width (k p : ℕ) := (k+2)*(k+1)+p+8
def bound (k : ℕ) := (2^(k+2))^(k+1)

lemma bound_pos (k : ℕ) : 0 < bound k := by unfold bound; positivity

lemma bound_ge (k : ℕ) : k+1 ≤ bound k := by
  have ht := (Nat.lt_two_pow_self : k+1 < 2^(k+1))
  unfold bound
  rw [← pow_mul]
  exact ht.le.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))

lemma space (k p : ℕ) : 2 ^ width k p = 256 * bound k * 2^p := by
  unfold width bound
  rw [pow_add, pow_add, pow_mul]
  ring

lemma small (k p : ℕ) : 10 * bound k < 2 ^ width k p := by
  rw [space]
  have hb := bound_pos k
  have h : 1 ≤ 2^p := Nat.two_pow_pos p
  exact lt_of_lt_of_le (by omega : 10*bound k < 256*bound k)
    (Nat.le_mul_of_pos_right _ h)

lemma recurrence_bounds (k t : ℕ) (ht : t < psiCutoff k) :
    fallingFactNat k t ≤ (2^(k+2))^t ∧ psiNumNat k t ≤ (2^(k+2))^t := by
  induction t with
  | zero => simp [fallingFactNat, psiNumNat]
  | succ t ih =>
    obtain ⟨hf,hn⟩ := ih (by omega)
    have h : t+1 ≤ k+1 := by unfold psiCutoff at ht; omega
    have ha : (k+1)+(t+1) ≤ 2^(k+2) := by
      rw [pow_succ]
      have := (Nat.lt_two_pow_self : k+1 < 2^(k+1))
      omega
    rw [fallingFactNat, psiNumNat, ite_eq_left ht, pow_succ']
    refine ⟨Nat.mul_le_mul (by omega) hf, ?_⟩
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ hf) (Nat.mul_le_mul_left _ hn)).trans
      (by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha)

lemma recurrence_fit {k t : ℕ} (ht : t < psiCutoff k) :
    fallingFactNat k t ≤ bound k ∧ psiNumNat k t ≤ bound k := by
  obtain ⟨hf,hn⟩ := recurrence_bounds k t ht
  have h : (2^(k+2))^t ≤ bound k := Nat.pow_le_pow_right (by positivity)
    (show t ≤ k+1 by unfold psiCutoff at ht; omega)
  exact ⟨hf.trans h, hn.trans h⟩

abbrev State (k p : ℕ) := SRamState 12 (4*k) (width k p)
abbrev Code (k p : ℕ) := SRamProg 12 (4*k) (width k p)
abbrev val {k p : ℕ} (s : State k p) (i : Fin 12) := (s.regs i).val

variable {k p : ℕ}

private lemma pass (a b : Code k p) (coins : ℕ → Bool) (s : State k p) :
    sramFinalState (.seq a b) coins s = sramFinalState b coins (sramFinalState a coins s) := rfl

def advance (k p t : ℕ) : Code k p := .seqList [
  .instr (.loadConst 3 (sramWrap _ (k+1))),
  .instr (.mulLo 3 3 2),
  .instr (.loadConst 4 (sramWrap _ (t+1))),
  .instr (.mulLo 4 4 1),
  .instr (.addMod 1 3 4),
  .instr (.loadConst 5 (sramWrap _ (k+1-(t+1)))),
  .instr (.mulLo 2 5 2)]

lemma advance_spec {t : ℕ} (ht : t+1 < psiCutoff k) (s : State k p) (coins : ℕ → Bool)
    (hn : val s 1 = psiNumNat k t) (hf : val s 2 = fallingFactNat k t) :
    let r := sramFinalState (advance k p t) coins s
    val r 1 = psiNumNat k (t+1) ∧ val r 2 = fallingFactNat k (t+1) ∧
    val r 0 = val s 0 ∧ val r 8 = val s 8 ∧ r.coinIdx = s.coinIdx := by
  obtain ⟨hf',hn'⟩ := recurrence_fit ht
  rw [psiNumNat, ite_eq_left ht] at hn'
  rw [fallingFactNat, Nat.add_sub_add_right] at hf'
  have h := small k p
  have ha := bound_ge k
  have hb : t+1 ≤ k+1 := by unfold psiCutoff at ht; omega
  unfold val at *
  simp [sramFinalState, advance, SRamProg.seqList, execSRam_seq, execSRamInstr,
    SRamState.setReg, -sramWrap_val, hn, hf]
  rw [sramWrap_val_of_lt (show k+1 < 2^width k p by omega),
    sramWrap_val_of_lt (show t+1 < 2^width k p by omega),
    sramWrap_val_of_lt (show k-t < 2^width k p by omega),
    sramWrap_val_of_lt (show (k+1)*fallingFactNat k t < 2^width k p by omega),
    sramWrap_val_of_lt (show (t+1)*psiNumNat k t < 2^width k p by omega),
    sramWrap_val_of_lt (hn'.trans_lt (by omega)), sramWrap_val_of_lt (hf'.trans_lt (by omega))]
  simp only [psiNumNat, ite_eq_left ht, fallingFactNat, Nat.add_sub_add_right, and_self]

def recurrence (k p : ℕ) : ℕ → Code k p
  | 0 => .seq (.instr (.loadConst 1 (sramWrap _ 1))) (.instr (.mov 2 1))
  | t+1 => .seq (recurrence k p t) (.seqList [
      .instr (.loadConst 3 (sramWrap _ t)), .instr (.cmpLt 6 3 0),
      .ifNz 6 (advance k p t) .nop])

private lemma branch (r : Fin 12) (a b : Code k p) (s : State k p) (coins : ℕ → Bool) :
    sramFinalState (.ifNz r a b) coins s =
      if val s r ≠ 0 then sramFinalState a coins s else sramFinalState b coins s := by
  simp only [sramFinalState, execSRam, val]
  split <;> rfl

lemma recurrence_spec {t : ℕ} (ht : t < psiCutoff k) (s : State k p) (coins : ℕ → Bool) :
    let r := sramFinalState (recurrence k p t) coins s
    val r 1 = psiNumNat k (min t (val s 0)) ∧ val r 2 = fallingFactNat k (min t (val s 0)) ∧
    val r 0 = val s 0 ∧ val r 8 = val s 8 ∧ r.coinIdx = s.coinIdx := by
  have h := small k p
  have ha := bound_ge k
  have h1 : (sramWrap (width k p) 1).val = 1 := sramWrap_val_of_lt (by omega)
  induction t with
  | zero =>
    simp [recurrence, sramFinalState, execSRam_seq, execSRamInstr, SRamState.setReg,
      val, -sramWrap_val, h1, psiNumNat, fallingFactNat]
  | succ t ih =>
    obtain ⟨hn,hf,hj,hb,hi⟩ := ih (by omega)
    let r := sramFinalState (recurrence k p t) coins s
    let u := (r.setReg 3 (sramWrap _ t)).setReg 6 (sramWrap _ (if t < val s 0 then 1 else 0))
    have he : sramFinalState (recurrence k p (t+1)) coins s =
        sramFinalState (.ifNz 6 (advance k p t) .nop) coins u := by
      have htt : (sramWrap (width k p) t).val = t :=
        sramWrap_val_of_lt (by unfold psiCutoff at ht; omega)
      rw [recurrence, pass]
      simp only [SRamProg.seqList, pass]
      change sramFinalState _ coins ((r.setReg 3 (sramWrap _ t)).setReg 6
        (sramWrap _ (if (sramWrap (width k p) t).val < val r 0 then 1 else 0))) = _
      rw [htt, show val r 0 = val s 0 from hj]
    have hu : val u 1 = val r 1 ∧ val u 2 = val r 2 ∧ val u 0 = val r 0 ∧
        val u 8 = val r 8 ∧ u.coinIdx = r.coinIdx := by
      simp [val,u,SRamState.setReg]
    dsimp only
    rw [he,branch]
    by_cases hlt : t < val s 0
    · have h6 : val u 6 ≠ 0 := by simp [u,val,SRamState.setReg,-sramWrap_val,hlt,h1]
      rw [ite_eq_left h6, min_eq_left hlt]
      rw [min_eq_left hlt.le] at hf hn
      obtain ⟨a,b,c,d,e⟩ := advance_spec ht u coins (hu.1.trans hn) (hu.2.1.trans hf)
      exact ⟨a,b,c.trans (hu.2.2.1.trans hj),d.trans (hu.2.2.2.1.trans hb),e.trans (hu.2.2.2.2.trans hi)⟩
    · have h6 : val u 6 = 0 := by
        change (sramWrap (width k p) (if t < val s 0 then 1 else 0)).val = 0
        simp [hlt]
      rw [ite_eq_right (not_not.mpr h6), min_eq_right (by omega)]
      rw [min_eq_right (by omega)] at hf hn
      exact ⟨hu.1.trans hn,hu.2.1.trans hf,hu.2.2.1.trans hj,hu.2.2.2.1.trans hb,hu.2.2.2.2.trans hi⟩

def fraction (k p : ℕ) : Code k p := .seqList [
  .instr (.loadConst 3 (sramWrap _ 3)),
  .instr (.mulLo 3 3 2),
  .instr (.loadConst 4 (sramWrap _ 2)),
  .instr (.mulLo 4 4 1),
  .instr (.addMod 1 3 4),
  .instr (.loadConst 5 (sramWrap _ 6)),
  .instr (.mulLo 2 5 2)]

def half (k p : ℕ) : Code k p := .seq
  (.instr (.loadConst 1 (sramWrap _ 1))) (.instr (.loadConst 2 (sramWrap _ 2)))

def chooseFraction (k p : ℕ) : Code k p := .seqList [
  .instr (.loadConst 3 (sramWrap _ (psiCutoff k))),
  .instr (.cmpLt 6 0 3),
  .ifNz 6 (fraction k p) (half k p)]

lemma fraction_spec (s : State k p) (coins : ℕ → Bool)
    (hn : val s 0 < psiCutoff k → val s 1 = psiNumNat k (val s 0))
    (hf : val s 0 < psiCutoff k → val s 2 = fallingFactNat k (val s 0)) :
    let r := sramFinalState (chooseFraction k p) coins s
    val r 1 = (psiCoinProbRatPair k (val s 0)).num.toNat ∧
    val r 2 = (psiCoinProbRatPair k (val s 0)).den ∧
    val r 0 = val s 0 ∧ val r 8 = val s 8 ∧ r.coinIdx = s.coinIdx := by
  have hb := bound_ge k
  have h := small k p
  have hc : psiCutoff k < 2^width k p := by unfold psiCutoff; omega
  let u := (s.setReg 3 (sramWrap _ (psiCutoff k))).setReg 6
    (sramWrap _ (if val s 0 < psiCutoff k then 1 else 0))
  have he : sramFinalState (chooseFraction k p) coins s =
      sramFinalState (.ifNz 6 (fraction k p) (half k p)) coins u := by
    simp only [chooseFraction, SRamProg.seqList, pass]
    change sramFinalState _ coins ((s.setReg 3 (sramWrap _ (psiCutoff k))).setReg 6
      (sramWrap _ (if val s 0 < (sramWrap (width k p) (psiCutoff k)).val then 1 else 0))) = _
    rw [sramWrap_val_of_lt hc]
  dsimp only
  rw [he, branch]
  by_cases hj : val s 0 < psiCutoff k
  · have h6 : val u 6 ≠ 0 := by
      change (sramWrap (width k p) (if val s 0 < psiCutoff k then 1 else 0)).val ≠ 0
      rw [ite_eq_left hj, sramWrap_val_of_lt (by omega)]
      decide
    rw [ite_eq_left h6, psiCoinProbRatPair, dite_eq_left hj]
    obtain ⟨hF,hN⟩ := recurrence_fit hj
    specialize hn hj
    specialize hf hj
    unfold val at *
    simp [fraction, SRamProg.seqList, sramFinalState, execSRam_seq, execSRamInstr,
      u, SRamState.setReg, -sramWrap_val, hn, hf]
    rw [sramWrap_val_of_lt (show 3 < 2^width k p by omega),
      sramWrap_val_of_lt (show 2 < 2^width k p by omega),
      sramWrap_val_of_lt (show 6 < 2^width k p by omega)]
    simp
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have h6 : val u 6 = 0 := by
      change (sramWrap (width k p) (if val s 0 < psiCutoff k then 1 else 0)).val = 0
      simp [hj]
    rw [ite_eq_right (not_not.mpr h6), psiCoinProbRatPair, dite_eq_right hj]
    simp [half, sramFinalState, execSRam_seq, execSRamInstr, u, SRamState.setReg, val,
      Nat.mod_eq_of_lt (show 1 < 2^width k p by omega), Nat.mod_eq_of_lt (show 2 < 2^width k p by omega)]

lemma numerator_bound (k j : ℕ) :
    (psiCoinProbRatPair k j).num.toNat ≤ 5*bound k := by
  unfold psiCoinProbRatPair
  split
  · next hj => obtain ⟨hf,hn⟩ := recurrence_fit hj; dsimp; omega
  · have := bound_pos k; dsimp; omega

def table (k p : ℕ) : Code k p := .seq (recurrence k p ((k+1)/6)) (.seq
  (chooseFraction k p) (.seqList [
    .instr (.loadConst 3 (sramWrap _ (2^p))),
    .instr (.mulLo 4 1 3),
    .instr (.divMod 7 5 4 2)]))

lemma table_mid (k j p : ℕ) : psiCoinCumTableNat k j p 1 =
    ((psiCoinProbRatPair k j).num.toNat * 2^p) / (psiCoinProbRatPair k j).den := by
  simp [psiCoinCumTableNat, ratCumTableFromPrefix, RatPair.floorDyadic]

lemma pow_fit (k p : ℕ) : 2^(p+1) < 2^width k p :=
  Nat.pow_lt_pow_right (by decide) (by unfold width; omega)

lemma table_spec (s : State k p) (coins : ℕ → Bool) :
    let r := sramFinalState (table k p) coins s
    val r 7 = psiCoinCumTableNat k (val s 0) p 1 ∧
    val r 3 = 2^p ∧ val r 0 = val s 0 ∧ val r 8 = val s 8 ∧ r.coinIdx = s.coinIdx := by
  let t := (k+1)/6
  let r := sramFinalState (recurrence k p t) coins s
  let u := sramFinalState (chooseFraction k p) coins r
  have ht : t < psiCutoff k := by unfold t psiCutoff; omega
  obtain ⟨hn,hf,hj,hb,hi⟩ := recurrence_spec ht s coins
  have hj' : val r 0 = val s 0 := hj
  have hu := fraction_spec r coins
    (fun h => by rw [hj'] at h ⊢; rw [min_eq_right (by unfold psiCutoff at h; unfold t; omega)] at hn; exact hn)
    (fun h => by rw [hj'] at h ⊢; rw [min_eq_right (by unfold psiCutoff at h; unfold t; omega)] at hf; exact hf)
  change val u 1 = _ ∧ val u 2 = _ ∧ val u 0 = _ ∧ val u 8 = _ ∧ u.coinIdx = _ at hu
  rw [hj'] at hu
  obtain ⟨hu1,hu2,hu0,hu8,hui⟩ := hu
  have h8 : val u 8 = val s 8 := hu8.trans hb
  have hi' : u.coinIdx = s.coinIdx := hui.trans hi
  have hpow : 2^p < 2^width k p := by have := pow_fit k p; rw [pow_succ] at this; omega
  have ha : val u 1 * 2^p < 2^width k p := by
    rw [hu1, space]
    have := numerator_bound k (val s 0)
    have := bound_pos k
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have hd : val u 2 ≠ 0 := by rw [hu2]; exact (psiCoinProbRatPair _ _).hden.ne'
  have hq := lt_of_le_of_lt (Nat.div_le_self (val u 1 * 2^p) (val u 2)) ha
  dsimp only
  rw [table, pass, pass, table_mid]
  rw [show sramFinalState (chooseFraction k p) coins (sramFinalState (recurrence k p ((k+1)/6)) coins s) = u from rfl]
  unfold val at *
  simp [SRamProg.seqList, sramFinalState, execSRam_seq, execSRamInstr, SRamState.setReg,
    -sramWrap_val, hd, h8, hi', hu0, sramWrap_val_of_lt hpow, sramWrap_val_of_lt ha, sramWrap_val_of_lt hq]
  rw [hu1,hu2]


def count (k p : ℕ) : ℕ → Code k p
  | 0 => .instr (.loadConst 0 (sramWrap _ 0))
  | t+1 => .seq (count k p t) (if 3*k ≤ t then .seqList [
      .instr (.loadConst 3 (sramWrap _ t)), .instr (.loadMem 4 3), .instr (.addMod 0 0 4)]
    else .nop)

def ones (k : ℕ) (o : QubitVec (4*k)) (t : ℕ) :=
  Finset.univ.filter fun c : Fin (4*k) => c.val < t ∧ 3*k ≤ c.val ∧ o c = 1

lemma count_spec (s : State k p) (coins : ℕ → Bool) (o : QubitVec (4*k))
    (hm : ∀ i, (s.mem i).val = (o i).val) (t : ℕ) (ht : t ≤ 4*k) :
    let r := sramFinalState (count k p t) coins s
    val r 0 = (ones k o t).card ∧ val r 8 = val s 8 ∧ r.mem = s.mem ∧ r.coinIdx = s.coinIdx := by
  induction t with
  | zero => simp [count, val, sramFinalState, execSRamInstr, SRamState.setReg, ones]
  | succ t ih =>
    obtain ⟨hc,hb,hmem,hi⟩ := ih (by omega)
    let r := sramFinalState (count k p t) coins s
    let i : Fin (4*k) := ⟨t,ht⟩
    have hb' : val r 8 = val s 8 := hb
    have hh : r.mem = s.mem := hmem
    have hi' : r.coinIdx = s.coinIdx := hi
    have hc' : val r 0 = (ones k o t).card := hc
    dsimp only
    rw [count, pass]
    by_cases h : 3*k ≤ t
    · rw [ite_eq_left h]
      have he : (ones k o (t+1)).card = (ones k o t).card + (o i).val := by
        by_cases ho : o i = 1
        · have he : ones k o (t+1) = insert i (ones k o t) := by
            ext x
            by_cases hx : x = i
            · subst x; simp [ones,ho,show i.val = t by rfl,h]
            · have hne : x.val ≠ t := fun e => hx (Fin.ext e)
              simp only [ones, Finset.mem_insert, hx, false_or, Finset.mem_filter, Finset.mem_univ,
                true_and, show x.val < t+1 ↔ x.val < t by omega]
          rw [he, Finset.card_insert_of_notMem (by simp [ones,i]), ho]
          rfl
        · have hz : (o i).val = 0 := by have := (o i).isLt; unfold Qubit at *; omega
          have he : ones k o (t+1) = ones k o t := by
            ext x
            by_cases hx : x = i
            · subst x; simp [ones,ho]
            · have hne : x.val ≠ t := fun e => hx (Fin.ext e)
              simp only [ones, show x.val < t+1 ↔ x.val < t by omega, Finset.mem_filter]
          rw [he,hz,add_zero]
      have hsize : 4*k < 2^width k p := by have := small k p; have := bound_ge k; omega
      have hfit : (ones k o t).card + (o i).val < 2^width k p := by
        rw [← he]
        exact lt_of_le_of_lt ((Finset.card_le_univ _).trans (by rw [Fintype.card_fin])) hsize
      change val (sramFinalState _ coins r) 0 = _ ∧ val (sramFinalState _ coins r) 8 = _ ∧
        (sramFinalState _ coins r).mem = _ ∧ (sramFinalState _ coins r).coinIdx = _
      unfold val at *
      simp [SRamProg.seqList, sramFinalState, execSRam_seq, execSRamInstr, SRamState.setReg,
        -sramWrap_val, sramWrap_val_of_lt (show t < 2^width k p by omega), SRamState.readMemNat, show 0 < 4*k by omega, Nat.mod_eq_of_lt (show t < 4*k from ht), hm, hc', hb', hh, hi', he]
      exact sramWrap_val_of_lt hfit
    · rw [ite_eq_right h]
      have he : ones k o (t+1) = ones k o t := by
        ext x
        simp only [ones, Finset.mem_filter]
        omega
      rw [he]
      exact ⟨hc,hb,hmem,hi⟩


lemma table_le (k j p : ℕ) : psiCoinCumTableNat k j p 1 ≤ 2^p := by
  have h2p : 0 < (2 : ℝ)^p := by positivity
  let q := psiCoinDist k j
  have hle : roundCumProbTable q p 1 ≤ 1 := by
    unfold roundCumProbTable
    split_ifs
    · exact le_rfl
    · rw [div_le_one h2p]
      have hc : cumProb q 1 ≤ 1 := by rw [← cumProb_last q]; exact cumProb_mono q (Fin.le_last _)
      exact (Int.floor_le _).trans (mul_le_of_le_one_left h2p.le hc)
  unfold q at hle
  rw [← psiCoinCumTableNat_eq_roundCumProbTable, div_le_one h2p] at hle
  exact_mod_cast hle

def threshold (k j p bin : ℕ) := if bin < 3*k then 2 * psiCoinCumTableNat k j p 1 else 2^p

lemma threshold_le (k j p bin : ℕ) : threshold k j p bin ≤ 2^(p+1) := by
  have := table_le k j p
  unfold threshold
  rw [pow_succ]
  split <;> omega

def sampler (k p : ℕ) : Code k p := .seq (sramUnifDyadicDraw (p+1) 9 5) (.seqList [
  .instr (.loadConst 4 (sramWrap _ (3*k))),
  .instr (.cmpLt 6 8 4),
  .ifNz 6 (.instr (.addMod 6 7 7)) (.instr (.mov 6 3)),
  .instr (.cmpLt 10 9 6),
  .instr (.loadConst 11 (sramWrap _ 0)),
  .instr (.cmpEq 10 10 11)])

def source (k p : ℕ) : Code k p := .seq (count k p (4*k)) (.seq (table k p) (sampler k p))

def outcome (k j p bin x : ℕ) : Qubit := if x < threshold k j p bin then 0 else 1

lemma sampler_spec (s : State k p) (cs : BitWord (p+1)) (j : ℕ)
    (ht : val s 7 = psiCoinCumTableNat k j p 1) (hp : val s 3 = 2^p) :
    let r := sramFinalState (sampler k p) (sramCoinStream s.coinIdx (p+1) cs) s
    val r 10 = (outcome k j p (val s 8) (msbWordToFinEquiv (p+1) cs).val).val ∧
      r.coinIdx = s.coinIdx + (p+1) := by
  let coins := sramCoinStream s.coinIdx (p+1) cs
  let u := sramFinalState (sramUnifDyadicDraw (p+1) 9 5) coins s
  have hu := sramUnifDyadicDraw_spec (show p+1 ≤ width k p by unfold width; omega)
    (show (9 : Fin 12) ≠ 5 by decide) coins s
  have hx : val u 9 = (msbWordToFinEquiv (p+1) cs).val := by
    rw [show val u 9 = _ from hu.1, msbWordToFinEquiv_val]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh : s.coinIdx ≤ s.coinIdx + i.val ∧ s.coinIdx+i.val < s.coinIdx+(p+1) := by omega
    simp [coins,sramCoinStream,hh]
  have hu7 : val u 7 = psiCoinCumTableNat k j p 1 :=
    (congrArg Fin.val (hu.2.2.2 7 (by decide) (by decide))).trans ht
  have hu3 : val u 3 = 2^p :=
    (congrArg Fin.val (hu.2.2.2 3 (by decide) (by decide))).trans hp
  have hu8 : val u 8 = val s 8 := congrArg Fin.val (hu.2.2.2 8 (by decide) (by decide))
  have hui : u.coinIdx = s.coinIdx + (p+1) := hu.2.2.1
  have h := small k p
  have ha := bound_ge k
  have h1 : (sramWrap (width k p) 1).val = 1 := sramWrap_val_of_lt (by omega)
  have h0 : (sramWrap (width k p) 0).val = 0 := sramWrap_val_of_lt (by omega)
  have h1nz : sramWrap (width k p) 1 ≠ 0 := by
    intro he; rw [he] at h1; contradiction
  have h0z : sramWrap (width k p) 0 = 0 := Fin.ext h0
  have hT : psiCoinCumTableNat k j p 1 + psiCoinCumTableNat k j p 1 < 2^width k p := by
    have := pow_fit k p
    rw [pow_succ] at this
    have := table_le k j p
    omega
  dsimp only
  rw [sampler,pass,show sramFinalState (sramUnifDyadicDraw (p+1) 9 5)
    (sramCoinStream s.coinIdx (p+1) cs) s = u from rfl]
  unfold val at *
  by_cases hb : (s.regs 8).val < 3*k <;>
    simp [SRamProg.seqList, sramFinalState, execSRam, execSRamInstr, SRamState.setReg,
      -sramWrap_val, sramWrap_val_of_lt (show 3*k < 2^width k p by omega), hu7,hu3,hu8,hui,hx,hb,
      h0,h1,sramWrap_val_of_lt hT,outcome,threshold,two_mul] <;>
    split_ifs <;> simp_all only [Fin.val_zero,Fin.val_one]

lemma source_spec (s : State k p) (cs : BitWord (p+1)) (bin : Fin (4*k)) (o : QubitVec (4*k))
    (hb : val s 8 = bin.val) (hm : ∀ i, (s.mem i).val = (o i).val) :
    let r := sramFinalState (source k p) (sramCoinStream s.coinIdx (p+1) cs) s
    val r 10 = (outcome k (oddCountersOfOutcome k o) p bin.val
      (msbWordToFinEquiv (p+1) cs).val).val ∧ r.coinIdx = s.coinIdx + (p+1) := by
  let coins := sramCoinStream s.coinIdx (p+1) cs
  let v := sramFinalState (count k p (4*k)) coins s
  let u := sramFinalState (table k p) coins v
  obtain ⟨hc,hb',_,hi⟩ := count_spec s coins o hm (4*k) le_rfl
  have hj : val v 0 = oddCountersOfOutcome k o := by
    simpa [ones, oddCountersOfOutcome] using hc
  obtain ⟨ht,hp,_,hu,hu'⟩ := table_spec v coins
  rw [hj] at ht
  have hui : u.coinIdx = s.coinIdx := hu'.trans hi
  have hub : val u 8 = bin.val := hu.trans (hb'.trans hb)
  have h := sampler_spec u cs _ ht hp
  dsimp only at h ⊢
  rw [hui,hub] at h
  rw [source,pass,pass]
  exact h

lemma coins_source (k p : ℕ) : sramMaxCoins (source k p) = p+1 := by
  have hc (t : ℕ) : sramMaxCoins (count k p t) = 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [count]
      split_ifs <;> simp [SRamProg.seqList,sramMaxCoins,ih,sramInstrCoins]
  have hr (t : ℕ) : sramMaxCoins (recurrence k p t) = 0 := by
    induction t <;> simp [recurrence, advance, SRamProg.seqList, sramMaxCoins, sramInstrCoins, *]
  simp [source,table,chooseFraction,fraction,half,sampler,SRamProg.seqList,
    sramMaxCoins, sramInstrCoins, hr, hc, sramUnifDyadicDraw_maxCoins]

def work (k p : ℕ) := (4*k + (k+1) + (p+1) + 4) * (256 * width k p ^ 2)

lemma work_source (k p : ℕ) : sramWorstBitOps (source k p) ≤ work k p := by
  have hw : 1 ≤ width k p := by unfold width; omega
  have hw' : width k p ≤ width k p ^ 2 := by nlinarith
  have ha : sramAddrWidth (4*k) ≤ width k p := by
    refine max_le hw ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_)
    have := bound_ge k
    have := small k p
    omega
  let A := 256 * width k p ^ 2
  have hc (t : ℕ) : sramWorstBitOps (count k p t) ≤ (t+1)*A := by
    induction t with
    | zero =>
      simp [count, sramWorstBitOps, sramInstrCost, sramAluCost, sramWordWidth,
        max_eq_right hw,A]; omega
    | succ t ih =>
      rw [count, sramWorstBitOps, add_mul _ 1 A,one_mul]
      apply Nat.add_le_add ih
      split_ifs <;> simp [SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramMemOpCost,
        sramAluCost, sramWordWidth,max_eq_right hw,A]; omega
  have hr (t : ℕ) : sramWorstBitOps (recurrence k p t) ≤ (t+1)*A := by
    induction t with
    | zero =>
      simp [recurrence,sramWorstBitOps,sramInstrCost,sramAluCost,sramWordWidth,
        max_eq_right hw,A]; omega
    | succ t ih =>
      rw [recurrence, sramWorstBitOps, add_mul _ 1 A,one_mul]
      apply Nat.add_le_add ih
      simp [SRamProg.seqList,advance,sramWorstBitOps,sramInstrCost,sramAluCost,
        sramMulCost,sramWordWidth,max_eq_right hw,A]; omega
  have ht : sramWorstBitOps (table k p) ≤ (k+1+2)*A := by
    rw [table, sramWorstBitOps, show k+1+2 = k+1+1+1 by omega, add_mul _ 1 A,one_mul]
    apply Nat.add_le_add ((hr _).trans (Nat.mul_le_mul_right _ (by omega)))
    simp [chooseFraction, fraction, half, SRamProg.seqList, sramWorstBitOps,sramInstrCost,
      sramAluCost,sramMulCost,sramWordWidth,max_eq_right hw,A]; omega
  have hs : sramWorstBitOps (sampler k p) ≤ (p+1+1)*A := by
    rw [sampler,sramWorstBitOps,add_mul _ 1 A,one_mul]
    apply Nat.add_le_add
    · refine (sramUnifDyadicDraw_worstBitOps _ _ _).trans ?_
      unfold A sramWordWidth
      rw [max_eq_right hw]
      have h : p+1 ≤ width k p := by unfold width; omega
      nlinarith [Nat.mul_le_mul_right (width k p) h, Nat.le_mul_of_pos_left (width k p ^ 2)
        (by omega : 0 < p+1)]
    · simp [SRamProg.seqList,sramWorstBitOps,sramInstrCost,sramAluCost,sramWordWidth,
        max_eq_right hw,A]; omega
  rw [source,sramWorstBitOps,sramWorstBitOps]
  exact (Nat.add_le_add (hc _) (Nat.add_le_add ht hs)).trans (by unfold work A; exact le_of_eq (by ring))


def readBit (s : State k p) : Qubit := ⟨val s 10 % 2,Nat.mod_lt _ (by decide)⟩

private lemma words_below (b t : ℕ) (ht : t ≤ 2^b) :
    (Finset.univ.filter (fun cs : BitWord b => (msbWordToFinEquiv b cs).val < t)).card = t := by
  conv_rhs => rw [← Finset.card_range t]
  refine Finset.card_bij (fun cs _ => (msbWordToFinEquiv b cs).val) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ a' _ haa; exact (msbWordToFinEquiv b).injective (Fin.ext haa)
  · intro y hy
    let i : Fin (2^b) := ⟨y,(Finset.mem_range.mp hy).trans_le ht⟩
    refine ⟨(msbWordToFinEquiv b).symm i, ?_, ?_⟩
    · simp [i,Finset.mem_range.mp hy]
    · rw [Equiv.apply_symm_apply]

theorem source_law (s : State k p) (bin : Fin (4*k)) (o : QubitVec (4*k))
    (hb : val s 8 = bin.val) (hm : ∀ i, (s.mem i).val = (o i).val) (c : Qubit) :
    (sramOutDistWith (p+1) (source k p) s readBit c : ℝ) =
      detExtraCoinProb1 k bin (oddCountersOfOutcome k o) p c := by
  let P := sramOutDistWith (p+1) (source k p) s readBit
  let j := oddCountersOfOutcome k o
  have h0 : (P 0 : ℝ) = detExtraCoinProb1 k bin j p 0 := by
    have hf : ∀ cs : BitWord (p+1),
        readBit (sramFinalState (source k p) (sramCoinStream s.coinIdx (p+1) cs) s) =
        outcome k j p bin.val (msbWordToFinEquiv (p+1) cs).val := by
      intro cs
      apply Fin.ext
      simp only [readBit,(source_spec s cs bin o hb hm).1]
      exact Nat.mod_eq_of_lt (Fin.isLt _)
    unfold P sramOutDistWith
    rw [probMap_apply]
    simp_rw [hf]
    have hg (x : ℕ) : outcome k j p bin.val x = 0 ↔ x < threshold k j p bin.val := by
      unfold outcome; split <;> simp_all
    simp_rw [hg]
    change (∑ _cs ∈ Finset.univ.filter (fun cs : BitWord (p+1) =>
      (msbWordToFinEquiv (p+1) cs).val < threshold k j p bin.val), (1:ℝ) / 2^(p+1)) = _
    rw [Finset.sum_const, words_below _ _ (threshold_le _ _ _ _), nsmul_eq_mul]
    have hz : psiCoinCumTableNat k j p 0 = 0 := by
      simp [psiCoinCumTableNat,ratCumTableFromPrefix,RatPair.floorDyadic,RatPair.ofNat]
    unfold detExtraCoinProb1 threshold
    split_ifs
    · change _ = ((psiCoinCumTableNat k j p 1 - psiCoinCumTableNat k j p 0 : ℕ) : ℝ) / _
      rw [hz,Nat.sub_zero]
      push_cast
      rw [pow_succ]; field_simp
    · push_cast; rw [pow_succ]; field_simp
  have hn := P.normalized
  rw [Fin.sum_univ_two, h0] at hn
  have hsum := compiledExtraCoinProb1_sum k bin j p
  rw [Fin.sum_univ_two, ← detExtraCoinProb1_eq_compiled, ← detExtraCoinProb1_eq_compiled] at hsum
  change (P c : ℝ) = detExtraCoinProb1 k bin j p c
  fin_cases c
  · exact h0
  · change (P 1 : ℝ) = detExtraCoinProb1 k bin j p 1
    linarith



/-! The binary hash uses the same registers as the measurement controller.
A fresh sign uses exactly one bit. -/

def bits (k : ℕ) := Nat.clog 2 k + 2

lemma bits_eq (hpow : k = 2^Nat.clog 2 k) : 2^bits k = 4*k := by
  unfold bits
  rw [pow_add, ← hpow]; ring

lemma bits_fit (k p : ℕ) : bits k ≤ width k p := by
  have hc : Nat.clog 2 k ≤ k := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    Nat.lt_two_pow_self.le
  unfold bits width
  nlinarith

def hash (k p : ℕ) : Code k p := sramUnifDyadicDraw (bits k) 8 5
def sign (k p : ℕ) : Code k p := sramUnifDyadicDraw 1 9 5

def readHash (hpow : k = 2^Nat.clog 2 k) (s : State k p) : Fin (4*k) :=
  Fin.cast (bits_eq hpow) ⟨val s 8 % 2^bits k, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def readSign (s : State k p) : Qubit := ⟨val s 9 % 2, Nat.mod_lt _ (by decide)⟩
theorem hash_law (s : State k p) (hpow : k = 2^Nat.clog 2 k) (bin : Fin (4*k)) :
    (sramOutDistWith (bits k) (hash k p) s (readHash hpow) bin : ℝ) = (4*k : ℝ)⁻¹ := by
  let b := Fin.cast (bits_eq hpow).symm bin
  have he := sramUnifDyadicDraw_dist (bits_fit k p) (show (8 : Fin 12) ≠ 5 by decide) s
  have h := congrArg (fun μ : ProbDistribution (Fin (2^bits k)) => (μ b : ℝ)) he
  dsimp only [sramOutDistWith, readHash, hash] at h ⊢
  rw [probMap_apply] at h ⊢
  have hf (x : Fin (2^bits k)) : Fin.cast (bits_eq hpow) x = bin ↔ x = b := by
    simp [b,Fin.ext_iff]
  simp_rw [hf]
  refine h.trans ?_
  change 1 / ((2^bits k : ℕ) : ℝ) = _
  rw [bits_eq hpow]
  simp

theorem sign_law (s : State k p) (g : Qubit) :
    (sramOutDistWith 1 (sign k p) s readSign g : ℝ) = (2:ℝ)⁻¹ := by
  have he := sramUnifDyadicDraw_dist (show 1 ≤ width k p by unfold width; omega)
    (show (9 : Fin 12) ≠ 5 by decide) s
  have h := congrArg (fun μ : ProbDistribution (Fin (2^1)) => (μ g : ℝ)) he
  refine h.trans ?_
  change 1 / ((2^1 : ℕ) : ℝ) = _
  norm_num

theorem hash_sign_cost (k p : ℕ) :
    sramWorstBitOps (hash k p) + sramWorstBitOps (sign k p) ≤ 24 * width k p ^ 2 ∧
    sramMaxCoins (hash k p) + sramMaxCoins (sign k p) = bits k + 1 := by
  constructor
  · refine (Nat.add_le_add (sramUnifDyadicDraw_worstBitOps _ _ _)
      (sramUnifDyadicDraw_worstBitOps _ _ _)).trans ?_
    have hw : 1 ≤ width k p := by unfold width; omega
    rw [sramWordWidth,max_eq_right hw]
    have h : 2 ≤ width k p := by unfold width; omega
    have hb := bits_fit k p
    nlinarith [Nat.mul_le_mul_right (width k p) hb]
  · rw [hash,sign,sramUnifDyadicDraw_maxCoins,sramUnifDyadicDraw_maxCoins]

/-- Registers 8, 9, 10 receive the hash, sign and extra coin. Memory contains the
measured ancilla bits. Register 10 returns the raw sign for the next offset readout. -/
def rawSign (k p : ℕ) : Code k p := .seqList [
  .instr (.loadConst 4 (sramWrap _ (3*k))),
  .instr (.cmpLt 6 8 4),
  .ifNz 6 (.seqList [
    .instr (.loadMem 4 8),
    .instr (.bitXor 4 9 4),
    .instr (.bitXor 10 4 10)]) .nop]

lemma rawSign_spec {m : ℕ} (s : State k p) (coins : ℕ → Bool) (x : SlotOutcome m k) (i : Fin m)
    (hb : val s 8 = (x.1 i).val) (hg : val s 9 = (x.2.1 i).val)
    (hx : val s 10 = (x.2.2.2 i).val) (hm : ∀ j, (s.mem j).val = (x.2.2.1 j).val) :
    val (sramFinalState (rawSign k p) coins s) 10 = (slotSignBit x i).val := by
  have h := small k p
  have ha := bound_ge k
  have h1 : (sramWrap (width k p) 1).val = 1 := sramWrap_val_of_lt (by omega)
  have h0 : (sramWrap (width k p) 0).val = 0 := sramWrap_val_of_lt (by omega)
  have hpos : 0 < 4*k := Nat.zero_lt_of_lt (x.1 i).isLt
  unfold val at *
  by_cases hbin : (x.1 i).val < 3*k
  · simp [rawSign, SRamProg.seqList, sramFinalState, execSRam, execSRamInstr,
      SRamState.setReg, -sramWrap_val, sramWrap_val_of_lt (show 3*k < 2^width k p by omega),
      SRamState.readMemNat,hpos,hb,hg,hx,hm,hbin,h1,Nat.mod_eq_of_lt (x.1 i).isLt,slotSignBit]
    generalize x.2.1 i = a
    generalize x.2.2.1 (x.1 i) = b
    generalize x.2.2.2 i = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [h1,h0,-sramWrap_val]
  · simp [rawSign,SRamProg.seqList,sramFinalState,execSRam,execSRamInstr,SRamState.setReg,
      -sramWrap_val,sramWrap_val_of_lt (show 3*k < 2^width k p by omega),hb,hx,hbin,h0,slotSignBit]

lemma rawSign_cost (k p : ℕ) :
    sramWorstBitOps (rawSign k p) ≤ 20 * width k p ∧ sramMaxCoins (rawSign k p) = 0 := by
  have hw : 1 ≤ width k p := by unfold width; omega
  have ha : sramAddrWidth (4*k) ≤ width k p := by
    refine max_le hw ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_)
    have := bound_ge k
    have := small k p
    omega
  simp [rawSign, SRamProg.seqList, sramWorstBitOps, sramInstrCost, sramMemOpCost,
    sramAluCost, sramWordWidth, max_eq_right hw, sramMaxCoins, sramInstrCoins]
  omega

end WUP.PauliTomography.ExtraCoin

