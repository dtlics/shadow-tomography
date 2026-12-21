import WUP.GeneralTomography.StructuralRetainedBank
import WUP.GeneralTomography.StructuralRetainedValid
import WUP.GeneralTomography.StructuralRetainedWire
import WUP.GeneralTomography.StructuralKeepMaskShift

noncomputable section
namespace WUP.GeneralTomography.RetainedBank
open WUP.Foundations WUP.BlockEncoding
variable {M P N q : ℕ}

def ready (N : ℕ) (hL : 0 < M+P) (a : Fin (2^q)) (b : BankBits M P) :=
  prep M hL (packedReg M P N q a b 0 0)

lemma ready_sel (N : ℕ) (hL : 0 < M+P) (a : Fin (2^q)) (b : BankBits M P)
    (j : Fin (M+P)) :
    (ready N hL a b).sel j = bit (zpref (retainedBankEquiv M P b) j.val < a.val) := by
  have he : qubitVecToNat ((qubitVecEquivFin q).symm a) = a.val :=
    congrArg Fin.val ((qubitVecEquivFin q).apply_symm_apply a)
  change bit (j.val < M+P ∧ zpref (retainedBankEquiv M P b) j.val < qubitVecToNat ((qubitVecEquivFin q).symm a)) = _
  simp [he]

lemma ready_pad (N : ℕ) (hL : 0 < M+P) (a : Fin (2^q)) (b : BankBits M P)
    (j : Fin (M+P)) :
    (ready N hL a b).pad j = bit (zpref (retainedBankEquiv M P b) j.val < M) := by
  change bit (j.val < M+P ∧ zpref (retainedBankEquiv M P b) j.val < M) = _
  simp

lemma ready_valid (hM : 0 < M) (hP : 0 < P) (N : ℕ)
    (a : Fin (2^q)) (b : BankBits M P) :
    (ready N (by omega) a b).valid = 1 ↔ isValidRunCode M P N b = true := by
  let R := ready N (by omega) a b
  let v := retainedBankEquiv M P b
  let last : Fin (M+P) := ⟨M+P-1, by omega⟩
  change bit ((∀ j, overValue R j = 0) ∧ (∀ j, badValue R j = 0) ∧ R.pad last = 0) = 1 ↔ _
  have hv := valid_iff_zpref hM hP N b
  dsimp only at hv
  rw [bit_eq_one, hv]
  have hp (j : Fin (M+P)) : R.pad j = bit (zpref v j.val < M) := ready_pad _ _ _ _ _
  have hb : R.bank = v := rfl
  simp only [overValue, badValue, hp, hb, bit_eq_zero, not_lt, not_and]
  constructor
  · rintro ⟨ho,ht,hl⟩
    refine ⟨?_,?_,?_⟩
    · intro j hj
      exact (qcases (v j)).resolve_right (ht j hj)
    · intro j hj
      specialize ho j
      rw [dite_eq_left hj, bit_eq_zero] at ho
      exact ho
    · intro j hj
      have he : j = last := by ext; dsimp [last]; omega
      subst j; exact hl
  · rintro ⟨ht,ho,hl⟩
    refine ⟨?_,?_,hl last (by dsimp [last]; omega)⟩
    · intro j
      split
      · rename_i hj
        exact (bit_eq_zero _).mpr (ho j hj)
      · rfl
    · intro j hj
      have hh : v j = 0 := ht j hj
      rw [hh]; decide

lemma hit_valid (hM : 0 < M) (hP : 0 < P) (a : Fin (2^q)) (b : BankBits M P)
    {j : Fin (M+P)} {m : ℕ} (hh : hit (ready N (by omega) a b) j m) :
    a.val < M ∧ isValidRunCode M P N b = true := by
  obtain ⟨_,hv,hp,hs,_⟩ := hh
  rw [ready_pad,bit_eq_one] at hp
  rw [ready_sel,bit_eq_zero] at hs
  exact ⟨by omega, (ready_valid hM hP N a b).mp hv⟩

lemma hit_lookup (hM : 0 < M) (hP : 0 < P) (a : Fin (2^q)) (b : BankBits M P)
    (ha : a.val < M) (hb : isValidRunCode M P N b = true) {s k : ℕ}
    (hl : runLookupStartLen M P b ⟨a.val,ha⟩ = some (s,k))
    (j : Fin (M+P)) (m : ℕ) :
    hit (ready N (by omega) a b) j m ↔ j.val = s ∧ m = k := by
  obtain ⟨hsk,hz,hones,hend⟩ := valid_lookup_zpref hM hP N b hb _ hl
  let v := retainedBankEquiv M P b
  have hs (l : Fin (M+P)) : zpref v l.val < a.val ↔ l.val < s := hz l
  constructor
  · rintro ⟨hjm,_,_,hsel,hprev,hzero,htrue⟩
    rw [ready_sel,bit_eq_zero,hs] at hsel
    have he : j.val = s := by
      by_cases hj : 0 < j.val
      · specialize hprev hj
        rw [ready_sel,bit_eq_one,hs] at hprev
        change j.val - 1 < s at hprev
        omega
      · omega
    refine ⟨he,?_⟩
    subst s
    change v ⟨j.val+m,hjm⟩ = 0 at hzero
    rcases lt_trichotomy m k with h|h|h
    · have hh : (0 : Qubit) = 1 := hzero.symm.trans (hones m h)
      contradiction
    · exact h
    · have hh : (0 : Qubit) = 1 := hend.symm.trans (htrue ⟨k,h⟩)
      contradiction
  · rintro ⟨he,rfl⟩
    subst s
    refine ⟨hsk, (ready_valid hM hP N a b).mpr hb, ?_, ?_, ?_, hend, fun t => hones _ t.isLt⟩
    · rw [ready_pad,bit_eq_one]
      by_cases hj : 0 < j.val
      · let l : Fin (M+P) := ⟨j.val-1,by omega⟩
        have hlt := (hs l).mpr (by dsimp [l]; omega)
        have hstep := bankZeros_step v l
        rw [show l.val + 1 = j.val by dsimp [l]; omega] at hstep
        change bankZeros v l.val < a.val at hlt
        change bankZeros v j.val < M
        have hbit := (bit (v l = 0)).isLt
        omega
      · simp [show j.val = 0 by omega,zpref,hM]
    · rw [ready_sel,bit_eq_zero,hs]; omega
    · intro hj
      rw [ready_sel,bit_eq_one,hs]
      dsimp; omega



lemma valid_lookup_exists (a : Fin (2^q)) (b : BankBits M P)
    (ha : a.val < M) (hb : isValidRunCode M P N b = true) :
    ∃ s k, k ≤ N ∧ runLookupStartLen M P b ⟨a.val,ha⟩ = some (s,k) := by
  obtain ⟨c,hc,hle,rfl⟩ := (isValidRunCode_iff b).mp hb
  exact ⟨_,_,hle _,runLookupStartLen_runEncodeVec c hc _⟩

lemma hit_uniq (hM : 0 < M) (hP : 0 < P) (a : Fin (2^q)) (b : BankBits M P)
    {m : ℕ} {i j : Fin (M+P)}
    (hi : hit (ready N (by omega) a b) i m) (hj : hit (ready N (by omega) a b) j m) :
    i = j := by
  obtain ⟨ha,hb⟩ := hit_valid hM hP a b hi
  obtain ⟨s,k,_,hl⟩ := valid_lookup_exists a b ha hb
  rw [hit_lookup hM hP a b ha hb hl] at hi hj
  exact Fin.ext (hi.1.trans hj.1.symm)

def maskOf (N : ℕ) (hL : 0 < M+P) (a : Fin (2^q)) (b : BankBits M P) :=
  maskValue (ready N hL a b)

open scoped Classical in
def readFlags (N : ℕ) (hL : 0 < M+P) (a : Fin (2^q)) (b : BankBits M P) (off : ℕ) :
    QubitVec N := fun k => bit (∃ j, hit (ready N hL a b) j (k.val + off))

lemma readFlags_at (hM : 0 < M) (hP : 0 < P) (a : Fin (2^q)) (b : BankBits M P)
    (ha : a.val < M) (hb : isValidRunCode M P N b = true) {s k : ℕ}
    (hl : runLookupStartLen M P b ⟨a.val,ha⟩ = some (s,k)) (off : ℕ) :
    readFlags N (by omega) a b off = fun i => bit (i.val + off = k) := by
  obtain ⟨hsk,_⟩ := valid_lookup_zpref hM hP N b hb _ hl
  funext i
  have he : (∃ j, hit (ready N (by omega) a b) j (i.val + off)) ↔ i.val + off = k := by
    simp only [hit_lookup hM hP a b ha hb hl]
    exact ⟨fun ⟨_,_,h⟩ => h, fun h => ⟨⟨s,by omega⟩,rfl,h⟩⟩
  simp [readFlags, bit, he]

lemma maskOf_at (hM : 0 < M) (hP : 0 < P) (a : Fin (2^q)) (b : BankBits M P)
    (ha : a.val < M) (hb : isValidRunCode M P N b = true) {s k : ℕ}
    (hl : runLookupStartLen M P b ⟨a.val,ha⟩ = some (s,k)) :
    maskOf N (by omega) a b = fun i => bit (s ≤ i.val) := by
  obtain ⟨_,hz,_⟩ := valid_lookup_zpref hM hP N b hb _ hl
  funext i
  simp only [maskOf, maskValue, ready_sel, bit_eq_zero, hz i, not_lt]

def loaded (M P N q : ℕ) (hL : 0 < M+P) (a : Fin (2^q)) (b : BankBits M P) (off : ℕ) :=
  packedReg M P N q a b (maskOf N hL a b) (readFlags N hL a b off)

theorem scanAll {X : Type} (hM : 0 < M) (hP : 0 < P) (N : ℕ)
    (a : X → Fin (2^q)) (b : X → BankBits M P) (off : ℕ) (hoff : off ≤ 1) :
    Go (fun x => packedReg M P N q (a x) (b x) 0 0)
      (fun x => loaded M P N q (by omega) (a x) (b x) off)
      (computeCost (M+P) N (scanWidth (M+P) q)) := by
  classical
  have hd : M+P < 2^scanWidth (M+P) q := by
    exact (Nat.lt_succ_self _).trans_le ((Nat.le_pow_clog (by decide : 1 < 2) (M+P+1)).trans
      (Nat.pow_le_pow_right (by decide) (by unfold scanWidth; omega)))
  exact Go.compute (fun x => packedReg M P N q (a x) (b x) 0 0) M (by omega) (by omega)
    (by unfold scanWidth; omega) hd (fun i => i.val + off) (by intro i; omega)
    (fun x => maskOf N (by omega) (a x) (b x))
    (fun x => readFlags N (by omega) (a x) (b x) off)
    (fun _ => rfl) (fun x _ _ _ => hit_uniq hM hP (a x) (b x)) (fun _ _ => bit_eq_one _)



structure Success (M P N q : ℕ) where
  a : Fin (2^q)
  b : BankBits M P
  s : Fin (M+P)
  k : Fin N
  ha : a.val < M
  hb : isValidRunCode M P N b = true
  hl : runLookupStartLen M P b ⟨a.val,ha⟩ = some (s.val,k.val+1)

namespace Success
variable (x : Success M P N q)
def out : BankBits M P := shiftOutBitAt (M+P) x.s.val x.b

theorem decr : retainedDecr M P N q x.a x.b = some (x.out,x.k.val+1) := by
  simp [retainedDecr,x.ha,runDecrement,x.hb,x.hl,out]

theorem first (hM : 0 < M) (hP : 0 < P) : x.b x.s = true := by
  obtain ⟨_,_,hones,_⟩ := valid_lookup_zpref hM hP N x.b x.hb _ x.hl
  have h : retainedBitEquiv (x.b x.s) = 1 := hones 0 (by omega)
  exact retainedBitEquiv.injective h

theorem after :
    isValidRunCode M P N x.out = true ∧
    runLookupStartLen M P x.out ⟨x.a.val,x.ha⟩ = some (x.s.val,x.k.val) := by
  let i : Fin M := ⟨x.a.val,x.ha⟩
  obtain ⟨c,hsum,hle,he⟩ := (isValidRunCode_iff x.b).mp x.hb
  have hl : runLookupStartLen M P x.b i = some (x.s.val,x.k.val+1) := x.hl
  rw [he, runLookupStartLen_runEncodeVec c hsum i] at hl
  obtain ⟨hpos,hval⟩ := Prod.mk.inj (Option.some.inj hl)
  have hdec : runDecrement M P N x.b i = some (x.out,x.k.val+1) := by
    simpa only [retainedDecr,dite_eq_left x.ha,i] using x.decr
  rw [he, runDecrement_runEncodeVec hsum hle i (by omega)] at hdec
  let c' := Function.update c i (c i - 1)
  have hout : runEncodeVec M P c' = x.out := (Prod.mk.inj (Option.some.inj hdec)).1
  have hle' (j : Fin M) : c' j ≤ c j := by
    by_cases hj : j = i
    · subst j; simp [c']
    · simp [c',hj]
  have hs' : ∑ j, c' j < P := (Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => hle' j)).trans_lt hsum
  have hpos' : runStartPos M c' i = runStartPos M c i := by
    unfold runStartPos
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hji : j ≠ i := fun h => by
      have hlt := (Finset.mem_filter.mp hj).2
      rw [h] at hlt; omega
    simp [c',hji]
  rw [← hout]
  refine ⟨isValidRunCode_runEncodeVec hs' (fun j => (hle' j).trans (hle j)),?_⟩
  change runLookupStartLen M P (runEncodeVec M P c') i = _
  rw [runLookupStartLen_runEncodeVec c' hs' i,hpos',hpos]
  simp [c',hval]

theorem flags (hM : 0 < M) (hP : 0 < P) :
    readFlags N (by omega) x.a x.b 1 = fun j => if j = x.k then 1 else 0 := by
  rw [readFlags_at hM hP x.a x.b x.ha x.hb x.hl]
  funext j
  simp [bit,Fin.ext_iff]

theorem post (hM : 0 < M) (hP : 0 < P) :
    {loaded M P N q (by omega) x.a x.b 1 with bank := retainedBankEquiv M P x.out} =
      loaded M P N q (by omega) x.a x.out 0 := by
  obtain ⟨hv,hl⟩ := x.after
  unfold loaded
  rw [maskOf_at hM hP x.a x.b x.ha x.hb x.hl,maskOf_at hM hP x.a x.out x.ha hv hl,
    readFlags_at hM hP x.a x.b x.ha x.hb x.hl,readFlags_at hM hP x.a x.out x.ha hv hl]
  simp [packedReg,bit]

theorem lower (hM : 0 < M) (hP : 0 < P) :
    Go (fun x : Success M P N q => loaded M P N q (by omega) x.a x.b 1)
      (fun x => loaded M P N q (by omega) x.a x.out 0) ((M+P)*100+6) := by
  have h := Go.shift (fun x : Success M P N q => loaded M P N q (by omega) x.a x.b 1)
    (fun x => x.b) (fun x => x.s) (fun _ _ => rfl)
    (fun x j => congrFun (maskOf_at hM hP x.a x.b x.ha x.hb x.hl) j)
    (fun x => x.first hM hP) (fun _ => rfl)
  have he : (fun x : Success M P N q =>
      {loaded M P N q (by omega) x.a x.b 1 with bank :=
        (fun j => retainedBitEquiv (shiftOutBitAt (M+P) x.s.val x.b j))}) =
      fun x => loaded M P N q (by omega) x.a x.out 0 := funext fun x => x.post hM hP
  rw [he] at h
  exact h
end Success

theorem classify (hM : 0 < M) (hP : 0 < P) (N : ℕ) (a : Fin (2^q)) (b : BankBits M P) :
    (retainedDecr M P N q a b = none ∧ readFlags N (by omega) a b 1 = 0) ∨
    ∃ x : Success M P N q, x.a = a ∧ x.b = b := by
  classical
  by_cases h : a.val < M ∧ isValidRunCode M P N b = true
  · obtain ⟨ha,hb⟩ := h
    obtain ⟨s,k,hk,hl⟩ := valid_lookup_exists a b ha hb
    obtain ⟨hs,_⟩ := valid_lookup_zpref hM hP N b hb _ hl
    cases k with
    | zero =>
      left
      rw [readFlags_at hM hP a b ha hb hl]
      refine ⟨by simp [retainedDecr,ha,runDecrement,hb,hl],?_⟩
      funext i; simp [bit]
    | succ k =>
      exact Or.inr ⟨⟨a,b,⟨s,by omega⟩,⟨k,hk⟩,ha,hb,hl⟩,rfl,rfl⟩
  · left
    constructor
    · by_cases ha : a.val < M
      · have hb : isValidRunCode M P N b ≠ true := fun hb => h ⟨ha,hb⟩
        simp [retainedDecr,ha,runDecrement,hb]
      · simp [retainedDecr,ha]
    · funext k
      apply (bit_eq_zero _).mpr
      rintro ⟨j,hj⟩
      exact h (hit_valid hM hP a b hj)



end WUP.GeneralTomography.RetainedBank

namespace WUP.GeneralTomography
open RetainedBank WUP.Foundations

/-- Exact Clifford+T implementation of the indexed lowering flag. The first word
computes the length in one-hot form. On every successful branch the second
word lowers the run and erases all workspace using the new length. -/
theorem retainedFlag (M P N q : ℕ) (hM : 0 < M) (hP : 0 < P) : RetainedFlag M P N q := by
  have hL : 0 < M+P := by omega
  let X := Fin (2^q) × BankBits M P
  have forward := scanAll hM hP N (fun x : X => x.1) (fun x => x.2) 1 le_rfl
  obtain ⟨w₁,π,h₁,e₁,p₁⟩ := Reach.packed (M:=M) (P:=P) (N:=N) (q:=q)
    (a:=fun x : X => x.1) (b:=fun x => x.2) (b':=fun x => x.2)
    (mask:=fun _ => 0) (f:=fun _ => 0)
    (mask':=fun x => maskOf N hL x.1 x.2) (f':=fun x => readFlags N hL x.1 x.2 1)
    forward
  have backward := Reach.trans (Success.lower (N:=N) (q:=q) hM hP)
    (Reach.symm (scanAll hM hP N (fun x : Success M P N q => x.a)
      (fun x => x.out) 0 (by decide)))
  obtain ⟨w₂,σ,h₂,e₂,p₂⟩ := Reach.packed (M:=M) (P:=P) (N:=N) (q:=q)
    (a:=fun x : Success M P N q => x.a) (b:=fun x => x.b) (b':=fun x => x.out)
    (mask:=fun x => maskOf N hL x.a x.b) (f:=fun x => readFlags N hL x.a x.b 1)
    (mask':=fun _ => 0) (f':=fun _ => 0) backward
  have hc : (M+P)*100+6 + computeCost (M+P) N (scanWidth (M+P) q) ≤
      retainedFlagCost M P N q := by
    simpa only [retainedFlagCost, scanWidth, Nat.add_assoc] using
      computeCost_bound (M+P) N (scanWidth (M+P) q)
  refine ⟨w₁,w₂,π,σ,by omega,h₂.trans hc,e₁,e₂,?_⟩
  intro a b
  refine ⟨(fun j => if h : j.val < M+P then maskOf N hL a b ⟨j.val,h⟩ else 0),
    readFlags N hL a b 1,?_,?_⟩
  · have hp := p₁ (a,b)
    rw [packedVec_zero] at hp
    exact hp
  · rcases classify hM hP N a b with hn | ⟨x,rfl,rfl⟩
    · exact Or.inl hn
    · have hp := p₂ x
      rw [packedVec_zero] at hp
      exact Or.inr ⟨x.out,x.k,x.decr,x.flags hM hP,hp⟩

end WUP.GeneralTomography


