import WUP.GeneralTomography.StructuralRetainedBankCore
noncomputable section
namespace WUP.GeneralTomography.RetainedBank
open WUP.Foundations WUP.BlockEncoding
variable {W X Y : Type} {a b k L N q d : ℕ}
def bankZeros (v : QubitVec L) (j : ℕ) : ℕ :=
  ((List.ofFn v).take j).count 0

theorem bankZeros_le (v : QubitVec L) (j : ℕ) : bankZeros v j ≤ L := by
  unfold bankZeros
  exact List.count_le_length.trans (by simp)

theorem bankZeros_step (v : QubitVec L) (j : Fin L) :
    bankZeros v (j.val+1) = bankZeros v j.val + (bit (v j = 0)).val := by
  unfold bankZeros
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp : j.val < (List.ofFn v).length)]
  by_cases h : v j = 0 <;> simp [List.count_append, bit, h]

variable {r r' : X → Reg L N q d}

theorem Go.toggle (hs : k ≤ 2*L + N + d + 8) (ctrl : Fin k → Wire L N q d)
    (out : Wire L N q d) (pat : QubitVec k)
    (hc : ∀ i j, ctrl i ≠ .aux j) (ho : ∀ j, out ≠ .aux j) (hd : ∀ i, out ≠ ctrl i)
    (h₁ : ∀ x, (r' x).get out =
      if ∀ i, (r x).get (ctrl i) = pat i then 1 - (r x).get out else (r x).get out)
    (h₂ : ∀ x i, i ≠ out → (r' x).get i = (r x).get i) : Go r r' (54*k+6) :=
  Reach.mcx ctrl (ax hs) out pat (fun i _ => hc i _) (ax_inj hs)
    (fun _ => ho _) hd (fun _ _ => rfl) h₁ h₂

theorem Go.tmp (R : X → Reg L N q d) (j : Fin L) (hz : ∀ x, (R x).tmp = 0) :
    Go R (fun x => {R x with tmp := bit ((R x).bank j = 0)}) 60 := by
  apply Go.toggle (k:=1) (by omega) (fun _ => .bank j) .tmp 0
  · intros; exact fun h => nomatch h
  · intros; exact fun h => nomatch h
  · intros; exact fun h => nomatch h
  · intro x
    simp [Reg.get, hz, bit]
  · intro x i hi
    cases i <;> first | rfl | contradiction

theorem Go.inc (R : X → Reg L N q d) (j : Fin L) (hz : ∀ x, (R x).tmp = 0)
    (hcnt : ∀ x, qubitVecToNat (R x).count = bankZeros (R x).bank j.val) :
    Go R (fun x => {R x with count := natToQubitVec d (bankZeros (R x).bank (j.val+1))})
      (60 + 31*d + 60) := by
  let R' := fun x => {R x with count := natToQubitVec d (bankZeros (R x).bank (j.val+1))}
  refine Reach.trans (Reach.trans (Go.tmp R j hz) ?_) (Reach.symm (Go.tmp R' j hz))
  apply Reach.inc (.tmp) Wire.count (ax (k:=d) (by omega))
  · exact fun _ _ h => Wire.count.inj h
  · exact ax_inj _
  · intros; exact fun h => nomatch h
  · intros; exact fun h => nomatch h
  · intros; exact fun h => nomatch h
  · intros; rfl
  · intro x
    change qubitVecToNat (natToQubitVec d _) =
      (qubitVecToNat (R x).count + (bit ((R x).bank j = 0)).val) % 2^d
    rw [qubitVecToNat_natToQubitVec, hcnt, bankZeros_step]
  · intro x i hi
    cases i with
    | count l => exact (hi ⟨l, rfl⟩).elim
    | _ => rfl



lemma toNat_zero (d : ℕ) : qubitVecToNat (0 : QubitVec d) = 0 := by
  exact congrArg Fin.val (qubitVecEquivFin_zero d)

lemma nat_zero (d : ℕ) : natToQubitVec d 0 = 0 := by
  simpa only [toNat_zero] using natToQubitVec_qubitVecToNat (0 : QubitVec d)

lemma toNat_extend (hq : q ≤ d) (v : QubitVec q) :
    qubitVecToNat (fun i : Fin d => if h : i.val < q then v ⟨i.val, h⟩ else 0) =
      qubitVecToNat v := by
  induction q generalizing d with
  | zero =>
    simp only [Nat.not_lt_zero, ↓reduceDIte]
    exact toNat_zero d
  | succ q ih =>
    cases d with
    | zero => omega
    | succ d =>
      simp only [qubitVecToNat, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte,
        Fin.val_succ, Nat.succ_lt_succ_iff]
      rw [← ih (d:=d) (by omega) (fun i => v i.succ)]
      rfl

def target (m : Option ℕ) (i : Fin d) : Wire L N q d :=
  match m with
  | none => if h : i.val < q then .idx ⟨i.val, h⟩ else .zero
  | some n => if natToQubitVec d n i = 1 then .one else .zero

def threshold (m : Option ℕ) (R : Reg L N q d) : ℕ :=
  m.getD (qubitVecToNat R.idx)

lemma qcases (v : Qubit) : v = 0 ∨ v = 1 := by fin_cases v <;> decide

lemma target_nat (m : Option ℕ) (R : Reg L N q d)
    (hq : q ≤ d) (ho : R.one = 1) (hm : threshold m R < 2^d) :
    qubitVecToNat (R.get ∘ target m) = threshold m R := by
  cases m with
  | none =>
    refine Eq.trans (congrArg qubitVecToNat ?_) (toNat_extend hq R.idx)
    funext i
    simp only [Function.comp_apply, target]
    split <;> rfl
  | some n =>
    have he : R.get ∘ target (some n) = natToQubitVec d n := by
      funext i
      rcases qcases (natToQubitVec d n i) with h|h <;> simp [target, h, Reg.get, ho]
    rw [he, qubitVecToNat_natToQubitVec]
    exact Nat.mod_eq_of_lt hm

def sweep (R : Reg L N q d) (m : Option ℕ) (j : ℕ) : QubitVec L :=
  fun i => bit (i.val < j ∧ bankZeros R.bank i.val < threshold m R)

/-- Before position j, the counter holds the number of delimiters already
visited. The two masks compare that count with the selected index and M. -/
def scanning (R : Reg L N q d) (M j : ℕ) : Reg L N q d :=
  { R with count := natToQubitVec d (bankZeros R.bank j)
           sel := sweep R none j
           pad := sweep R (some M) j }

theorem Go.cmp (m : Option ℕ) (out : Wire L N q d)
    (hout : (∃ j, out = .sel j) ∨ (∃ j, out = .pad j))
    (hq : q ≤ d) (ho : ∀ x, (r x).one = 1) (ht : ∀ x, (r x).tmp = 0)
    (hm : ∀ x, threshold m (r x) < 2^d)
    (h₁ : ∀ x, (r' x).get out =
      if qubitVecToNat (r x).count < threshold m (r x)
      then 1 - (r x).get out else (r x).get out)
    (h₂ : ∀ x i, i ≠ out → (r' x).get i = (r x).get i) :
    Go r r' (48*d+1) := by
  apply Reach.lt Wire.count (target m) out (ax (k:=d+1) (by omega)) .tmp .spare
  · exact ax_inj _
  · simp [ax]
  · cases m <;> intro i j <;> simp only [target, ax] <;> split <;> simp
  · simp
  · cases m <;> intro i <;> simp only [target] <;> split <;> simp
  · simp [ax]
  · simp
  · cases m <;> intro i <;> simp only [target] <;> split <;> simp
  · simp [ax]
  · simp
  · rcases hout with ⟨j,rfl⟩|⟨j,rfl⟩ <;> simp [ax]
  · rcases hout with ⟨j,rfl⟩|⟨j,rfl⟩ <;> simp
  · rcases hout with ⟨j,rfl⟩|⟨j,rfl⟩ <;> cases m <;> intro i <;>
      simp only [target] <;> split <;> simp
  · rcases hout with ⟨j,rfl⟩|⟨j,rfl⟩ <;> simp
  · rcases hout with ⟨j,rfl⟩|⟨j,rfl⟩ <;> simp
  · intros; rfl
  · exact ht
  · intro; rfl
  · intro x
    simp only [Function.comp_apply]
    rw [target_nat m _ hq (ho x) (hm x)]
    exact h₁ x
  · exact h₂

lemma sweep_ne (R : Reg L N q d) (m : Option ℕ) (i j : Fin L) (h : i ≠ j) :
    sweep R m (j.val+1) i = sweep R m j.val i := by
  unfold sweep
  have he : i.val < j.val+1 ↔ i.val < j.val := by omega
  simp [he]

theorem Go.scan (R : X → Reg L N q d) (M : ℕ) (hM : M ≤ L) (hq : q ≤ d) (hd : L < 2^d)
    (ho : ∀ x, (R x).one = 1) (ht : ∀ x, (R x).tmp = 0) :
    Go (fun x => scanning (R x) M 0) (fun x => scanning (R x) M L)
      (L*((48*d+1)+(48*d+1)+(60+31*d+60))) := by
  apply Reach.loop (fun j => Reg.get ∘ fun x => scanning (R x) M j)
  intro i hi
  let j : Fin L := ⟨i,hi⟩
  let A := fun x => {scanning (R x) M i with sel := sweep (R x) none (i+1)}
  let B := fun x => {A x with pad := sweep (R x) (some M) (i+1)}
  have hz (x : X) : qubitVecToNat (natToQubitVec d (bankZeros (R x).bank i)) =
      bankZeros (R x).bank i := by
    rw [qubitVecToNat_natToQubitVec, Nat.mod_eq_of_lt ((bankZeros_le _ _).trans_lt hd)]
  have h₁ : Go (fun x => scanning (R x) M i) A (48*d+1) := by
    apply Go.cmp (r:=fun x => scanning (R x) M i) none (.sel j) (.inl ⟨j,rfl⟩) hq ho ht
    · intro x
      exact (qubitVecToNat_lt (R x).idx).trans_le (Nat.pow_le_pow_right (by decide) hq)
    · intro x
      simp [Reg.get, A, scanning, sweep, bit, j, hz, threshold]
    · intro x w hw
      cases w with
      | sel l => exact sweep_ne (R x) none l j (fun h => hw (by rw [h]))
      | _ => rfl
  have h₂ : Go A B (48*d+1) := by
    apply Go.cmp (r:=A) (some M) (.pad j) (.inr ⟨j,rfl⟩) hq ho ht
    · intro x
      exact hM.trans_lt hd
    · intro x
      simp [Reg.get, B, A, scanning, sweep, bit, j, hz, threshold]
    · intro x w hw
      cases w with
      | pad l => exact sweep_ne (R x) (some M) l j (fun h => hw (by rw [h]))
      | _ => rfl
  exact Reach.trans (Reach.trans h₁ h₂) (Go.inc B j ht hz)



def fillUntil (f : QubitVec L) (n : ℕ) : QubitVec L := fun i => if i.val < n then f i else 0

theorem Go.array {K : ℕ} (R : QubitVec K → X → Reg L N q d)
    (f : X → QubitVec K) (cost : ℕ)
    (step : ∀ j : Fin K, Go (fun x => R (fillUntil (f x) j.val) x)
      (fun x => R (fillUntil (f x) (j.val+1)) x) cost) :
    Go (R 0) (fun x => R (f x) x) (K * cost) := by
  have h := Reach.loop (fun n => Reg.get ∘ fun x => R (fillUntil (f x) n) x) K cost
    (fun j hj => step ⟨j,hj⟩)
  have h₀ (v : QubitVec K) : fillUntil v 0 = 0 := funext fun i => ite_eq_right (by omega)
  have hL (v : QubitVec K) : fillUntil v K = v := funext fun i => ite_eq_left i.isLt
  simp only [h₀,hL] at h
  exact h

lemma fill_ne (v : QubitVec L) {i j : Fin L} (h : i ≠ j) :
    fillUntil v (j.val+1) i = fillUntil v j.val i := by
  simp [fillUntil, show i.val < j.val+1 ↔ i.val < j.val by omega]

def maskValue (R : Reg L N q d) : QubitVec L := fun i => bit (R.sel i = 0)

theorem Go.copyMask (R : X → Reg L N q d) :
    Go (fun x => {R x with mask := 0}) (fun x => {R x with mask := maskValue (R x)}) (L*60) := by
  apply Go.array (fun a x => {R x with mask := a}) (fun x => maskValue (R x))
  intro j
  apply Go.toggle (k:=1) (by omega) (fun _ => .sel j) (.mask j) 0
  · simp
  · simp
  · simp
  · intro x
    simp [Reg.get, fillUntil, maskValue, bit]
  · intro x w hw
    cases w with
    | mask l => exact fill_ne (maskValue (R x)) (j:=j) (i:=l) (fun h => hw (by rw [h]))
    | _ => rfl



/-- All-ones windows identify runs above the truncation ceiling. -/
def overValue (R : Reg L N q d) : QubitVec L :=
  fun j => if h : j.val + N < L then
    bit (∀ t : Fin (N+1), R.bank ⟨j.val + t.val, by omega⟩ = 1) else 0

def badValue (R : Reg L N q d) : QubitVec L :=
  fun j => bit (R.pad j = 0 ∧ R.bank j = 1)

theorem Go.over (R : X → Reg L N q d) :
    Go (fun x => {R x with over := 0}) (fun x => {R x with over := overValue (R x)})
      (L*(54*(N+1)+6)) := by
  apply Go.array (fun a x => {R x with over := a}) (fun x => overValue (R x))
  intro j
  by_cases hj : j.val + N < L
  · apply Go.toggle (k:=N+1) (by omega)
      (fun t => .bank ⟨j.val + t.val, by omega⟩) (.over j) (fun _ => 1)
    · simp
    · simp
    · simp
    · intro x
      simp [Reg.get, fillUntil, overValue, bit, hj]
    · intro x w hw
      cases w with
      | over l => exact fill_ne (overValue (R x)) (j:=j) (i:=l) (fun h => hw (by rw [h]))
      | _ => rfl
  · have he (x : X) : fillUntil (overValue (R x)) (j.val+1) =
        fillUntil (overValue (R x)) j.val := by
      funext i
      by_cases hi : i = j
      · subst i; simp [fillUntil, overValue, hj]
      · exact fill_ne _ hi
    simp only [he]
    exact Reach.mono (Reach.refl _) (Nat.zero_le _)

theorem Go.bad (R : X → Reg L N q d) :
    Go (fun x => {R x with bad := 0}) (fun x => {R x with bad := badValue (R x)})
      (L*(54*2+6)) := by
  apply Go.array (fun a x => {R x with bad := a}) (fun x => badValue (R x))
  intro j
  apply Go.toggle (k:=2) (by omega) (fun t => if t = 0 then .pad j else .bank j)
    (.bad j) (fun t => if t = 0 then 0 else 1)
  · intro i a; split <;> simp
  · simp
  · intro i; split <;> simp
  · intro x
    simp [Reg.get, fillUntil, badValue, bit, Fin.forall_fin_two]
  · intro x w hw
    cases w with
    | bad l => exact fill_ne (badValue (R x)) (j:=j) (i:=l) (fun h => hw (by rw [h]))
    | _ => rfl

theorem Go.pattern (l : List (Wire L N q d × Qubit)) (out : Wire L N q d)
    (hl : l.length ≤ 2*L + N + d + 8)
    (hc : ∀ p ∈ l, ∀ i, p.1 ≠ .aux i) (ho : ∀ j, out ≠ .aux j)
    (hd : ∀ p ∈ l, out ≠ p.1)
    (h₁ : ∀ x, (r' x).get out =
      if ∀ p ∈ l, (r x).get p.1 = p.2 then 1 - (r x).get out else (r x).get out)
    (h₂ : ∀ x i, i ≠ out → (r' x).get i = (r x).get i) : Go r r' (54*l.length+6) := by
  apply Go.toggle hl (fun i => (l.get i).1) out (fun i => (l.get i).2)
    (fun i => hc _ (l.get_mem i)) ho (fun i => hd _ (l.get_mem i)) _ h₂
  intro x
  rw [h₁]
  congr 1
  apply propext
  constructor
  · exact fun h i => h _ (l.get_mem i)
  · intro h p hp
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    exact h i

def validValue (R : Reg L N q d) (hL : 0 < L) : Qubit :=
  bit ((∀ j, R.over j = 0) ∧ (∀ j, R.bad j = 0) ∧ R.pad ⟨L-1,by omega⟩ = 0)

theorem Go.valid (R : X → Reg L N q d) (hL : 0 < L) :
    Go (fun x => {R x with valid := 0}) (fun x => {R x with valid := validValue (R x) hL})
      (54*(L+L+1)+6) := by
  let l : List (Wire L N q d × Qubit) :=
    List.ofFn (fun j : Fin L => (.over j, 0)) ++
    List.ofFn (fun j : Fin L => (.bad j, 0)) ++ [(.pad ⟨L-1,by omega⟩,0)]
  have hl : l.length = L+L+1 := by simp [l,Nat.add_assoc]
  rw [← hl]
  apply Go.pattern l .valid (by omega)
  · simp only [l, List.mem_append, List.mem_ofFn, List.mem_singleton]
    rintro p ((⟨i,rfl⟩ | ⟨i,rfl⟩) | rfl) <;> simp
  · simp
  · simp only [l, List.mem_append, List.mem_ofFn, List.mem_singleton]
    rintro p ((⟨i,rfl⟩ | ⟨i,rfl⟩) | rfl) <;> simp
  · intro x
    simp [l, List.mem_ofFn, or_imp, forall_and, Reg.get, validValue, bit]
  · intro x w hw
    cases w <;> first | rfl | contradiction



open scoped Classical in
def hit (R : Reg L N q d) (j : Fin L) (m : ℕ) : Prop :=
  ∃ h : j.val + m < L, R.valid = 1 ∧ R.pad j = 1 ∧ R.sel j = 0 ∧
    (∀ h' : 0 < j.val, R.sel ⟨j.val-1,by omega⟩ = 1) ∧
    R.bank ⟨j.val+m,h⟩ = 0 ∧ (∀ t : Fin m, R.bank ⟨j.val+t.val,by omega⟩ = 1)

theorem Go.hitToggle (R R' : X → Reg L N q d) (j : Fin L) (m : ℕ) (hm : m ≤ N)
    (k : Fin N) (ho : ∀ x, (R x).one = 1) (hR : ∀ x, R' x = {R x with flag := (R' x).flag})
    (h₁ : ∀ x, (R' x).flag k =
      @ite Qubit (hit (R x) j m) (Classical.propDecidable _) (1 - (R x).flag k) ((R x).flag k))
    (h₂ : ∀ x i, i ≠ k → (R' x).flag i = (R x).flag i) :
    Go R R' (54*(N+5)+6) := by
  classical
  have hsame (x : X) (w : Wire L N q d) (hw : w ≠ .flag k) :
      (R' x).get w = (R x).get w := by
    rw [hR x]
    cases w with
    | flag i => exact h₂ x i (fun h => hw (by rw [h]))
    | _ => rfl
  by_cases hj : j.val + m < L
  · let prev : Wire L N q d := if h : 0 < j.val then .sel ⟨j.val-1,by omega⟩ else .one
    let l : List (Wire L N q d × Qubit) :=
      [(.valid,1), (.pad j,1), (.sel j,0), (prev,1), (.bank ⟨j.val+m,hj⟩,0)] ++
      List.ofFn (fun t : Fin m => (.bank ⟨j.val+t.val,by omega⟩,1))




    have hl : l.length = 5+m := by simp [l]; omega
    refine Reach.mono (Go.pattern l (.flag k) (by omega) ?_ (by simp) ?_ ?_ hsame) (by omega)
    · intro p hp
      simp only [l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_ofFn] at hp
      rcases hp with (rfl|rfl|rfl|rfl|rfl)|⟨t,rfl⟩ <;> simp [prev]
      split <;> simp
    · intro p hp
      simp only [l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_ofFn] at hp
      rcases hp with (rfl|rfl|rfl|rfl|rfl)|⟨t,rfl⟩ <;> simp [prev]
      split <;> simp
    · intro x
      change (R' x).flag k = _
      rw [h₁]
      by_cases h : 0 < j.val <;>
        simp [l, List.mem_ofFn, or_imp, forall_and, Reg.get, hit, hj, prev, h, ho]
  · have he : R' = R := by
      funext x
      have hf : (R' x).flag = (R x).flag := by
        funext i
        by_cases hi : i = k
        · subst i; rw [h₁]; simp [hit,hj]
        · exact h₂ x i hi
      exact (hR x).trans (by rw [hf])
    rw [he]
    exact Reach.mono (Reach.refl _) (Nat.zero_le _)

open scoped Classical in
theorem Go.flags (R : X → Reg L N q d) (m : Fin N → ℕ) (hm : ∀ k, m k ≤ N)
    (ho : ∀ x, (R x).one = 1)
    (uniq : ∀ x k i j, hit (R x) i (m k) → hit (R x) j (m k) → i = j) :
    Go (fun x => {R x with flag := 0})
      (fun x => {R x with flag := fun k => bit (∃ j, hit (R x) j (m k))})
      (N*(L*(54*(N+5)+6))) := by
  let f : X → QubitVec N := fun x k => bit (∃ j, hit (R x) j (m k))
  apply Go.array (fun a x => {R x with flag := a}) f
  intro k
  let A := fun (n : ℕ) (x : X) => {R x with flag := (fun i =>
    if i = k then bit (∃ j : Fin L, j.val < n ∧ hit (R x) j (m k))
    else fillUntil (f x) k.val i)}
  have h₀ : A 0 = fun x => {R x with flag := fillUntil (f x) k.val} := by
    funext x
    simp only [A]
    congr 1
    funext i
    by_cases hi : i = k <;> simp [hi, fillUntil, bit]
  have hL : A L = fun x => {R x with flag := fillUntil (f x) (k.val+1)} := by
    funext x
    simp only [A]
    congr 1
    funext i
    by_cases hi : i = k
    · subst i; simp [fillUntil, f]
    · simp only [hi, ↓reduceIte, fill_ne _ hi]
  rw [← h₀, ← hL]
  apply Reach.loop (fun n => Reg.get ∘ A n)
  intro n hn
  let j : Fin L := ⟨n,hn⟩
  apply Go.hitToggle (A n) (A (n+1)) j (m k) (hm k) k (fun x => ho x) (fun _ => rfl)
  · intro x
    change (A (n+1) x).flag k =
      if hit (R x) j (m k) then 1 - (A n x).flag k else (A n x).flag k
    by_cases h : hit (R x) j (m k)
    · have hpre : ¬∃ i : Fin L, i.val < n ∧ hit (R x) i (m k) := by
        rintro ⟨i,hi,h'⟩
        rw [uniq x k i j h' h] at hi
        exact (Nat.lt_irrefl n hi)
      have hpost : ∃ i : Fin L, i.val < n+1 ∧ hit (R x) i (m k) :=
        ⟨j, Nat.lt_succ_self n, h⟩
      simp only [A, bit, hpre, hpost, h, ↓reduceIte, sub_zero]
    · have he : (∃ i : Fin L, i.val < n+1 ∧ hit (R x) i (m k)) ↔
          ∃ i : Fin L, i.val < n ∧ hit (R x) i (m k) := by
        constructor
        · rintro ⟨i,hi,h'⟩
          have hij : i ≠ j := fun e => h (e ▸ h')
          exact ⟨i, by have hh : i.val ≠ n := fun e => hij (Fin.ext e); omega, h'⟩
        · rintro ⟨i,hi,h'⟩
          exact ⟨i,by omega,h'⟩
      simp only [A, bit, h, he, ↓reduceIte]
  · intro x i hi
    simp [A, hi]



def blank (R : Reg L N q d) : Reg L N q d :=
  { bank := R.bank, idx := R.idx, mask := R.mask, flag := R.flag }

def prep (M : ℕ) (hL : 0 < L) (R : Reg L N q d) : Reg L N q d :=
  let s := scanning {blank R with one := 1} M L
  let b := {s with over := overValue s, bad := badValue s}
  {b with valid := validValue b hL}

def prepCost (L N d : ℕ) :=
  6 + L*((48*d+1)+(48*d+1)+(60+31*d+60)) + L*(54*(N+1)+6) +
  L*(54*2+6) + (54*(L+L+1)+6)

theorem Go.prep (R : X → Reg L N q d) (M : ℕ) (hM : M ≤ L) (hL : 0 < L)
    (hq : q ≤ d) (hd : L < 2^d) :
    Go (blank ∘ R) (RetainedBank.prep M hL ∘ R) (prepCost L N d) := by
  let A := fun x => {blank (R x) with one := 1}
  let B := fun x => scanning (A x) M L
  let C := fun x => {B x with over := overValue (B x)}
  let D := fun x => {C x with bad := badValue (C x)}
  have h₀ : Go (blank ∘ R) A 6 := by
    apply Go.toggle (k:=0) (by omega) Fin.elim0 .one 0
    · exact fun i => i.elim0
    · simp
    · exact fun i => i.elim0
    · intro x; simp [A, blank, Reg.get]
    · intro x w hw
      cases w <;> first | rfl | contradiction
  have h₁ := Go.scan A M hM hq hd (fun _ => rfl) (fun _ => rfl)
  have hstart : (fun x => scanning (A x) M 0) = A := by
    funext x
    have hs (m : Option ℕ) : sweep (A x) m 0 = 0 := by
      funext i; simp [sweep,bit]
    simp only [scanning, hs]
    simp [A,blank,bankZeros,nat_zero]
  rw [hstart] at h₁
  exact Reach.trans (Reach.trans (Reach.trans (Reach.trans h₀ h₁) (Go.over B)) (Go.bad C))
    (Go.valid D hL)





def computeCost (L N d : ℕ) :=
  prepCost L N d + L*60 + N*(L*(54*(N+5)+6)) + prepCost L N d

/-- Copy out just the suffix mask and one-hot length, then reverse the
preparation on the same data, restoring all other wires. -/
theorem Go.compute (R : X → Reg L N q d) (M : ℕ) (hM : M ≤ L) (hL : 0 < L)
    (hq : q ≤ d) (hd : L < 2^d)
    (m : Fin N → ℕ) (hm : ∀ k, m k ≤ N)
    (mask : X → QubitVec L) (f : X → QubitVec N)
    (hmask : ∀ x, mask x = maskValue (RetainedBank.prep M hL (R x)))
    (uniq : ∀ x k i j, hit (RetainedBank.prep M hL (R x)) i (m k) →
      hit (RetainedBank.prep M hL (R x)) j (m k) → i = j)
    (hf : ∀ x k, f x k = 1 ↔ ∃ j, hit (RetainedBank.prep M hL (R x)) j (m k)) :
    Go (fun x => {blank (R x) with mask := 0, flag := 0})
      (fun x => {blank (R x) with mask := mask x, flag := f x}) (computeCost L N d) := by
  classical
  let A : X → Reg L N q d := fun x => {R x with mask := 0, flag := 0}
  let B := fun x => {R x with mask := mask x, flag := f x}
  let C := RetainedBank.prep M hL ∘ B
  have hcopy : Go (RetainedBank.prep M hL ∘ A)
      (fun x => {C x with flag := 0}) (L*60) := by
    have hg := Go.copyMask (RetainedBank.prep M hL ∘ A)
    have he (x : X) : maskValue ((RetainedBank.prep M hL ∘ A) x) = mask x := (hmask x).symm
    simp only [he] at hg
    exact hg
  have hflag : Go (fun x => {C x with flag := 0}) C (N*(L*(54*(N+5)+6))) := by
    have hg := Go.flags C m hm (fun _ => rfl) uniq
    have he (x : X) : (fun k => bit (∃ j, hit (C x) j (m k))) = (C x).flag := by
      funext k
      change bit (∃ j, hit (RetainedBank.prep M hL (R x)) j (m k)) = f x k
      rcases qcases (f x k) with h|h <;> simp [← hf x k, h, bit]
    simp only [he] at hg
    exact hg
  exact Reach.trans (Reach.trans (Reach.trans (Go.prep A M hM hL hq hd) hcopy) hflag)
    (Reach.symm (Go.prep B M hM hL hq hd))



theorem computeCost_bound (L N d : ℕ) :
    L*100+6 + computeCost L N d ≤ 100000*(L+1)*(N+d+1)^2 := by
  unfold computeCost prepCost
  ring_nf
  omega







