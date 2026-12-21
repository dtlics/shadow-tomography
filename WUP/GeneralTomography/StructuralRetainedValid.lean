import WUP.GeneralTomography.StructuralRetainedFlag

open WUP.Foundations
namespace WUP.GeneralTomography.RetainedBank

set_option maxHeartbeats 1000000

def zpref {L : ℕ} (v : QubitVec L) (j : ℕ) : ℕ := ((List.ofFn v).take j).count 0

private def z (l : List Bool) (j : ℕ) := (l.take j).count false
private def bit (l : List Bool) (j : ℕ) := l.getD j false
private def block (k : ℕ) (l : List Bool) := List.replicate k true ++ false :: l

private lemma blen (k : ℕ) (l : List Bool) : (block k l).length = k + 1 + l.length := by
  simp [block]; omega

private lemma bhead (k : ℕ) (l : List Bool) (j : ℕ) (hj : j ≤ k) :
    z (block k l) j = 0 ∧ bit (block k l) j = decide (j < k) := by
  induction k generalizing j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hj; exact ⟨rfl,rfl⟩
  | succ k ih =>
    cases j with
    | zero => simp [bit, z, block, List.replicate_succ]
    | succ j =>
      have e : block (k+1) l = true :: block k l := by simp [block, List.replicate_succ]
      rw [e]
      simpa [bit, z, List.getD] using ih j (by omega)

private lemma btail (k : ℕ) (l : List Bool) (j : ℕ) :
    z (block k l) (k+1+j) = z l j + 1 ∧ bit (block k l) (k+1+j) = bit l j := by
  induction k with
  | zero =>
    rw [show 0+1+j = j+1 by omega]
    simp [z, bit, block, List.getD]
  | succ k ih =>
    have e : block (k+1) l = true :: block k l := by simp [block, List.replicate_succ]
    rw [e, show k+1+1+j = k+1+j+1 by omega]
    simpa [bit, z, List.getD] using ih

private def Good (m N : ℕ) (l : List Bool) : Prop :=
  0 < l.length ∧
  (∀ j, j < l.length → m ≤ z l j → bit l j = false) ∧
  (∀ j, j+N < l.length → ¬∀ t, t ≤ N → bit l (j+t) = true) ∧
  (∀ j, j+1 = l.length → m ≤ z l j)

private lemma good_block (m N k : ℕ) (l : List Bool) :
    Good (m+1) N (block k l) ↔ k ≤ N ∧ Good m N l := by
  unfold Good
  rw [blen]
  constructor
  · rintro ⟨_, ha, hb, hc⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · by_contra! hn
      apply hb 0 (by omega)
      intro t ht
      rw [zero_add, (bhead k l t (by omega)).2, decide_eq_true (by omega)]
    · by_contra! hn
      have h := hc k (by omega)
      rw [(bhead k l k le_rfl).1] at h
      omega
    · intro j hj hz
      rw [← (btail k l j).2]
      apply ha _ (by omega)
      rw [(btail k l j).1]; omega
    · intro j hj hall
      apply hb (k+1+j) (by omega)
      intro t ht
      rw [Nat.add_assoc, (btail k l (j+t)).2]
      exact hall _ ht
    · intro j hj
      have h := hc (k+1+j) (by omega)
      rw [(btail k l j).1] at h
      omega
  · rintro ⟨hk, hl, ha, hb, hc⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro j hj hz
      by_cases h : j ≤ k
      · rw [(bhead k l j h).1] at hz; omega
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ j by omega)
      rw [(btail k l t).1] at hz
      rw [(btail k l t).2]
      exact ha _ (by omega) (by omega)
    · intro j hj hall
      by_cases h : j ≤ k
      · have hbad := hall (k-j) (by omega)
        rw [Nat.add_sub_of_le h, (bhead k l k le_rfl).2] at hbad
        simp at hbad
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ j by omega)
      apply hb t (by omega)
      intro u hu
      rw [← (btail k l (t+u)).2, ← Nat.add_assoc]
      exact hall _ hu
    · intro j hj
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ j by omega)
      rw [(btail k l t).1]
      have := hc t (by omega)
      omega

private lemma split_block (l : List Bool) :
    (∃ k r, l = block k r) ∨ l = List.replicate l.length true := by
  induction l with
  | nil => exact Or.inr rfl
  | cons a l ih =>
    cases a with
    | false => exact Or.inl ⟨0, l, rfl⟩
    | true =>
      rcases ih with ⟨k,r,rfl⟩ | h
      · exact Or.inl ⟨k+1,r,by simp [block, List.replicate_succ]⟩
      · right; rw [List.length_cons, List.replicate_succ, ← h]

private lemma split_good {m N : ℕ} {l : List Bool} (h : Good (m+1) N l) :
    ∃ k r, l = block k r := by
  rcases split_block l with e | e
  · exact e
  have hpos := h.1
  have hz := h.2.2.2 (l.length-1) (by omega)
  unfold z at hz
  have hzero : (l.take (l.length-1)).count false = 0 := by
    generalize l.length - 1 = t
    rw [e]
    rw [List.take_replicate]
    apply List.count_eq_zero_of_not_mem
    simp
  omega

private lemma good_zero (N : ℕ) (l : List Bool) :
    Good 0 N l ↔ ∃ d, 0 < d ∧ l = List.replicate d false := by
  constructor
  · intro h
    refine ⟨l.length, h.1, ?_⟩
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have he := h.2.1 i hi (Nat.zero_le _)
    simpa [bit, List.getD, hi] using he
  · rintro ⟨d, hd, rfl⟩
    have hf : ∀ j, j < d → bit (List.replicate d false) j = false := by
      intro j hj
      simp [bit, List.getD, hj]
    unfold Good
    rw [List.length_replicate]
    refine ⟨hd, fun j hj _ => hf j hj, ?_, fun _ _ => Nat.zero_le _⟩
    intro j hj hall
    have he := hall 0 (Nat.zero_le _)
    rw [hf _ (by omega)] at he
    contradiction

private lemma body_succ {m : ℕ} (c : Fin (m+1) → ℕ) (l : List Bool) :
    runEncodeBody (m+1) c ++ l =
      block (c 0) (runEncodeBody m (fun i => c i.succ) ++ l) := by
  simp [runEncodeBody, List.finRange_succ, List.flatMap_map, block]

private lemma good_iff (m N : ℕ) (l : List Bool) :
    Good m N l ↔ ∃ (c : Fin m → ℕ) (d : ℕ), 0 < d ∧ (∀ i, c i ≤ N) ∧
      l = runEncodeBody m c ++ List.replicate d false := by
  induction m generalizing l with
  | zero =>
    rw [good_zero]
    constructor
    · rintro ⟨d,hd,rfl⟩
      exact ⟨fun _ => 0,d,hd,fun _ => Nat.zero_le _,by simp [runEncodeBody]⟩
    · rintro ⟨c,d,hd,_,rfl⟩
      exact ⟨d,hd,by simp [runEncodeBody]⟩
  | succ m ih =>
    constructor
    · intro h
      obtain ⟨k,r,rfl⟩ := split_good h
      obtain ⟨hk,hr⟩ := (good_block _ _ _ _).mp h
      obtain ⟨c,d,hd,hc,rfl⟩ := (ih _).mp hr
      refine ⟨Fin.cons k c,d,hd,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hk
        | succ i => simpa using hc i
      · rw [body_succ]; simp
    · rintro ⟨c,d,hd,hc,rfl⟩
      rw [body_succ,good_block]
      exact ⟨hc _,(ih _).mpr ⟨_,d,hd,fun i => hc i.succ,rfl⟩⟩

private lemma bit_bank {M P : ℕ} (b : BankBits M P) (i : Fin (M+P)) :
    bit (bankToList M P b) i.val = b i := by
  simp [bit, bankToList, List.getD, i.isLt]

private lemma bank_good {M P : ℕ} (N : ℕ) (b : BankBits M P) :
    isValidRunCode M P N b = true ↔ Good M N (bankToList M P b) := by
  rw [isValidRunCode_iff,good_iff]
  constructor
  · rintro ⟨c,hs,hc,rfl⟩
    rw [bankToList_runEncodeVec c hs]
    exact ⟨c,M+P-(runEncodeBody M c).length,by rw [runEncodeBody_length]; omega,hc,rfl⟩
  · rintro ⟨c,d,hd,hc,he⟩
    have hl := congrArg List.length he
    rw [bankToList_length,List.length_append,List.length_replicate,runEncodeBody_length] at hl
    refine ⟨c,by omega,hc,?_⟩
    have he' : bankToList M P b = runEncodeList M P c := by
      unfold runEncodeList
      dsimp only
      rw [he,runEncodeBody_length,show M + P - ((∑ i, c i) + M) = d by omega]
    funext i
    have e := bit_bank b i
    rw [he'] at e
    exact e.symm

private lemma map_count (l : List Bool) :
    (l.map retainedBitEquiv).count 0 = l.count false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp [ih, show retainedBitEquiv true = 1 from rfl,
      show retainedBitEquiv false = 0 from rfl]

private lemma zp_eq {M P : ℕ} (b : BankBits M P) (j : ℕ) :
    zpref (retainedBankEquiv M P b) j = z (bankToList M P b) j := by
  have he : List.ofFn (retainedBankEquiv M P b) = (bankToList M P b).map retainedBitEquiv := by
    apply List.ext_getElem (by simp [bankToList])
    intro i hi hi'
    simp [bankToList]
    rfl
  unfold zpref z
  rw [he,← List.map_take,map_count]

private lemma bit_equiv {M P : ℕ} (b : BankBits M P) (i : Fin (M+P)) :
    (retainedBankEquiv M P b i = 0 ↔ bit (bankToList M P b) i.val = false) ∧
    (retainedBankEquiv M P b i = 1 ↔ bit (bankToList M P b) i.val = true) := by
  rw [bit_bank]
  change (retainedBitEquiv (b i) = 0 ↔ _) ∧ (retainedBitEquiv (b i) = 1 ↔ _)
  cases b i <;> decide

theorem valid_iff_zpref {M P : ℕ} (hM : 0 < M) (_hP : 0 < P) (N : ℕ) (b : BankBits M P) :
    let v := retainedBankEquiv M P b
    isValidRunCode M P N b = true ↔
    (∀ j : Fin (M+P), zpref v j.val ≥ M → v j = 0) ∧
    (∀ j : Fin (M+P), ∀ hj : j.val+N < M+P, ¬∀ t : Fin (N+1),
      v ⟨j.val+t.val,by omega⟩ = 1) ∧
    (∀ j : Fin (M+P), j.val+1 = M+P → zpref v j.val ≥ M) := by
  dsimp only
  rw [bank_good]
  unfold Good
  rw [bankToList_length]
  simp only [zp_eq, (bit_equiv b _).1, (bit_equiv b _).2]
  constructor
  · rintro ⟨_,ha,hb,hc⟩
    refine ⟨fun j => ha j.val j.isLt, ?_, fun j => hc j.val⟩
    intro j hj hall
    exact hb j.val hj (fun t ht => hall ⟨t,by omega⟩)
  · rintro ⟨ha,hb,hc⟩
    refine ⟨by omega, fun j hj => ha ⟨j,hj⟩, ?_, fun j hj => hc ⟨j,by omega⟩ hj⟩
    intro j hj hall
    exact hb ⟨j,by omega⟩ hj (fun t => hall t.val (by omega))

private lemma good_scan {l : List Bool} {m N i s k : ℕ} (h : Good m N l)
    (hi : i < m) (hs : scanRunAux i 0 l = some (s,k)) :
    s+k < l.length ∧ (∀ j, z l j < i ↔ j < s) ∧
    (∀ t, t < k → bit l (s+t) = true) ∧ bit l (s+k) = false := by
  suffices hgen : ∀ (i m p s k : ℕ) (l : List Bool), Good m N l → i < m →
      scanRunAux i p l = some (s,k) →
      ∃ a, s = p+a ∧ a+k < l.length ∧ (∀ j, z l j < i ↔ j < a) ∧
      (∀ t, t < k → bit l (a+t) = true) ∧ bit l (a+k) = false by
    obtain ⟨a,rfl,ha⟩ := hgen i m 0 s k l h hi hs
    simpa using ha
  intro i
  induction i with
  | zero =>
    intro m p s k l h hi hs
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨d,r,rfl⟩ := split_good h
      have ht : ((block d r).takeWhile (· = true)).length = d := by
        clear hs h
        induction d with
        | zero => simp [block]
        | succ d ih =>
          rw [show block (d+1) r = true :: block d r by simp [block,List.replicate_succ]]
          simpa using ih
      simp only [scanRunAux,ht,Option.some.injEq,Prod.mk.injEq] at hs
      obtain ⟨rfl,rfl⟩ := hs
      refine ⟨0,by omega,by rw [blen]; omega,by simp,?_,?_⟩
      · intro t ht'
        rw [zero_add,(bhead d r t ht'.le).2,decide_eq_true ht']
      · rw [zero_add,(bhead d r d le_rfl).2]; simp
  | succ i ih =>
    intro m p s k l h hi hs
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨d,r,rfl⟩ := split_good h
      have ht : ((block d r).takeWhile (· = true)).length = d ∧
          (block d r).dropWhile (· = true) = false :: r := by
        clear hs h
        induction d with
        | zero => simp [block]
        | succ d ih =>
          rw [show block (d+1) r = true :: block d r by simp [block,List.replicate_succ]]
          simpa using ih
      simp only [scanRunAux,ht.1,ht.2] at hs
      obtain ⟨a,he,ha,hz,hb,hc⟩ := ih m (p+d+1) s k r ((good_block _ _ _ _).mp h).2 (by omega) hs
      refine ⟨d+1+a,by omega,by rw [blen]; omega,?_,?_,?_⟩
      · intro j
        by_cases hj : j ≤ d
        · rw [(bhead d r j hj).1]; omega
        obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ j by omega)
        rw [(btail d r t).1]
        have := hz t
        omega
      · intro t ht'
        rw [Nat.add_assoc,(btail d r (a+t)).2]
        exact hb _ ht'
      · rw [Nat.add_assoc,(btail d r (a+k)).2]
        exact hc

theorem valid_lookup_zpref {M P : ℕ} (_hM : 0 < M) (_hP : 0 < P) (N : ℕ)
    (b : BankBits M P) (hb : isValidRunCode M P N b = true) (i : Fin M) {s k : ℕ}
    (hsk : runLookupStartLen M P b i = some (s,k)) :
    let v := retainedBankEquiv M P b
    ∃ h : s+k < M+P, (∀ j : Fin (M+P), zpref v j.val < i.val ↔ j.val < s) ∧
      (∀ t : ℕ, ∀ _ : t < k, v ⟨s+t,by omega⟩ = 1) ∧ v ⟨s+k,h⟩ = 0 := by
  obtain ⟨hl,hz,ht,hend⟩ := good_scan ((bank_good N b).mp hb) i.isLt hsk
  rw [bankToList_length] at hl
  refine ⟨hl,?_,?_,(bit_equiv b _).1.mpr hend⟩
  · intro j
    rw [zp_eq]
    exact hz _
  · intro t ht'
    exact (bit_equiv b _).2.mpr (ht _ ht')

end WUP.GeneralTomography.RetainedBank

