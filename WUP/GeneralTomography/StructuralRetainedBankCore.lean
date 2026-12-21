import WUP.GeneralTomography.SharpRetainedH3Core
import WUP.GeneralTomography.CliffordTGadgets

/-! Exact reversible circuits for the compressed bank in Appendix H. -/
noncomputable section
namespace WUP.GeneralTomography.RetainedBank

open WUP.Foundations WUP.BlockEncoding

variable {W X Y : Type} {a b k : ℕ}

def Reach (s t : X → W → Qubit) (cost : ℕ) : Prop :=
  ∀ (Q : ℕ) (e : W ↪ Fin Q),
    ∃ (word : List (CliffordTGate Q)) (π : Equiv.Perm (QubitVec Q)),
      word.length ≤ cost ∧ evalCliffordTWord word = permMat π ∧
      ∀ x z, (∀ i, z (e i) = s x i) →
        (∀ i, π z (e i) = t x i) ∧ (∀ j, j ∉ Set.range e → π z j = z j)

theorem Reach.refl (s : X → W → Qubit) : Reach s s 0 := by
  intro Q e
  exact ⟨[], Equiv.refl _, le_rfl, by simp [evalCliffordTWord, permMat_one],
    fun _ _ h => ⟨h, fun _ _ => rfl⟩⟩

variable {s t u : X → W → Qubit}

theorem Reach.mono (h : Reach s t a) (hle : a ≤ b) : Reach s t b := by
  intro Q e
  obtain ⟨w, π, hw, hπ, hp⟩ := h Q e
  exact ⟨w, π, hw.trans hle, hπ, hp⟩

theorem Reach.trans (h : Reach s t a) (g : Reach t u b) : Reach s u (a+b) := by
  intro Q e
  obtain ⟨w, π, hw, hπ, hp⟩ := h Q e
  obtain ⟨v, σ, hv, hσ, hs⟩ := g Q e
  refine ⟨v ++ w, π.trans σ, by simp only [List.length_append]; omega,
    by rw [evalCliffordTWord_append, hπ, hσ, permMat_mul], ?_⟩
  intro x z hz
  obtain ⟨ht, h₁⟩ := hp x z hz
  obtain ⟨hu, h₂⟩ := hs x _ ht
  exact ⟨hu, fun j hj => (h₂ j hj).trans (h₁ j hj)⟩

theorem Reach.symm (h : Reach s t a) : Reach t s a := by
  classical
  intro Q e
  obtain ⟨w, π, hw, hπ, hp⟩ := h Q e
  refine ⟨adjointCliffordTWord w, π.symm, by rwa [adjointCliffordTWord_length],
    by rw [evalCliffordTWord_adjoint, hπ, permMat_conjTranspose], ?_⟩
  intro x z hz
  let y : QubitVec Q := fun j => if h : ∃ i, e i = j then s x h.choose else z j
  have hy (i : W) : y (e i) = s x i := by
    dsimp [y]
    split
    · rename_i hi
      rw [e.injective hi.choose_spec]
    · rename_i hi
      exact (hi ⟨i, rfl⟩).elim
  have hother (j : Fin Q) (hj : j ∉ Set.range e) : y j = z j := dite_eq_right hj
  obtain ⟨ht, h₁⟩ := hp x y hy
  have he : π.symm z = y := by
    apply π.symm_apply_eq.mpr
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      exact (hz i).trans (ht i).symm
    · exact ((h₁ j hj).trans (hother j hj)).symm
  rw [he]
  exact ⟨hy, hother⟩

theorem Reach.map (h : Reach s t a) (f : Y → X) : Reach (s ∘ f) (t ∘ f) a := by
  intro Q e
  obtain ⟨w, π, hw, hπ, hp⟩ := h Q e
  exact ⟨w, π, hw, hπ, fun y => hp (f y)⟩

theorem Reach.loop (f : ℕ → X → W → Qubit) (n cost : ℕ)
    (step : ∀ j, j < n → Reach (f j) (f (j+1)) cost) :
    Reach (f 0) (f n) (n*cost) := by
  induction n with
  | zero => simpa using Reach.refl (f 0)
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (ih (fun j hj => step j (by omega))).trans (step n (by omega))

theorem Reach.mcx (ctrl aux : Fin k → W) (out : W) (pat : QubitVec k)
    (hd : ∀ i j, ctrl i ≠ aux j) (ha : Function.Injective aux)
    (hoa : ∀ i, out ≠ aux i) (hoc : ∀ i, out ≠ ctrl i)
    (hz : ∀ x i, s x (aux i) = 0)
    (h₁ : ∀ x, t x out = if ∀ i, s x (ctrl i) = pat i then 1 - s x out else s x out)
    (h₂ : ∀ x i, i ≠ out → t x i = s x i) :
    Reach s t (54*k+6) := by
  intro Q e
  have hD := fun i j => e.injective.ne (hd i j)
  have hA := e.injective.comp ha
  have hO := fun i => e.injective.ne (hoa i)
  obtain ⟨π, hπ, hs⟩ := evalCliffordTWord_mcxPattern k (e ∘ ctrl) (e ∘ aux) (e out)
    hD hA hO (fun i => e.injective.ne (hoc i)) pat
  refine ⟨_, π, mcxPatternWord_length_le _ _ _ _ _ _ _ _, hπ, ?_⟩
  intro x z hx
  rw [hs z (fun i => (hx _).trans (hz x i))]
  constructor
  · intro i
    by_cases hi : i = out
    · subst i
      simp only [Function.update_self, Function.comp_apply, hx, h₁]
    · rw [Function.update_of_ne (e.injective.ne hi), hx, h₂ x i hi]
  · intro j hj
    rw [Function.update_of_ne (show j ≠ e out from fun h => hj ⟨out, h.symm⟩)]



theorem Reach.inc (en : W) (cnt aux : Fin k → W)
    (hc : Function.Injective cnt) (ha : Function.Injective aux)
    (hec : ∀ i, en ≠ cnt i) (hea : ∀ i, en ≠ aux i)
    (hd : ∀ i j, cnt i ≠ aux j)
    (hz : ∀ x i, s x (aux i) = 0)
    (h₁ : ∀ x, qubitVecToNat (t x ∘ cnt) =
      (qubitVecToNat (s x ∘ cnt) + (s x en).val) % 2^k)
    (h₂ : ∀ x i, i ∉ Set.range cnt → t x i = s x i) :
    Reach s t (31*k) := by
  intro Q e
  obtain ⟨π, hπ, hs⟩ := evalCliffordTWord_incMod k (e en) (e ∘ cnt) (e ∘ aux)
    (e.injective.comp hc) (e.injective.comp ha) (fun i => e.injective.ne (hec i))
    (fun i => e.injective.ne (hea i)) (fun i j => e.injective.ne (hd i j))
  refine ⟨_, π, incModWord_length_le _ _ _ _ _ _ _ _ _, hπ, ?_⟩
  intro x z hx
  obtain ⟨hf, hv⟩ := hs z (fun i => (hx _).trans (hz x i))
  have hv' : (fun i => π z (e (cnt i))) = t x ∘ cnt := by
    apply (qubitVecEquivFin k).injective
    apply Fin.ext
    change qubitVecToNat (fun i => π z (e (cnt i))) = qubitVecToNat (t x ∘ cnt)
    rw [h₁]
    simpa only [Function.comp_def, hx] using hv
  constructor
  · intro i
    by_cases hi : i ∈ Set.range cnt
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun hv' j
    · rw [hf, hx, h₂ x i hi]
      rintro ⟨j, hj⟩
      exact hi ⟨j, e.injective hj⟩
  · intro j hj
    apply hf
    rintro ⟨i, rfl⟩
    exact hj ⟨_, rfl⟩

theorem Reach.lt (xs ys : Fin k → W) (out : W) (bor : Fin (k+1) → W) (u v : W)
    (hb : Function.Injective bor)
    (hxb : ∀ i j, xs i ≠ bor j) (hyb : ∀ i j, ys i ≠ bor j)
    (hux : ∀ i, u ≠ xs i) (huy : ∀ i, u ≠ ys i) (hub : ∀ i, u ≠ bor i)
    (hvx : ∀ i, v ≠ xs i) (hvy : ∀ i, v ≠ ys i) (hvb : ∀ i, v ≠ bor i)
    (huv : u ≠ v) (hob : ∀ i, out ≠ bor i) (hox : ∀ i, out ≠ xs i)
    (hoy : ∀ i, out ≠ ys i) (hou : out ≠ u) (hov : out ≠ v)
    (hz : ∀ x i, s x (bor i) = 0) (hu : ∀ x, s x u = 0) (hv : ∀ x, s x v = 0)
    (h₁ : ∀ x, t x out = if qubitVecToNat (s x ∘ xs) < qubitVecToNat (s x ∘ ys)
      then 1 - s x out else s x out)
    (h₂ : ∀ x i, i ≠ out → t x i = s x i) :
    Reach s t (48*k+1) := by
  intro Q e
  obtain ⟨π, hπ, hs⟩ := evalCliffordTWord_ltCmp k (e ∘ xs) (e ∘ ys) (e out)
    (e ∘ bor) (e u) (e v) (e.injective.comp hb)
    (fun i j => e.injective.ne (hxb i j)) (fun i j => e.injective.ne (hyb i j))
    (fun i => e.injective.ne (hux i)) (fun i => e.injective.ne (huy i))
    (fun i => e.injective.ne (hub i)) (fun i => e.injective.ne (hvx i))
    (fun i => e.injective.ne (hvy i)) (fun i => e.injective.ne (hvb i))
    (e.injective.ne huv) (fun i => e.injective.ne (hob i))
    (fun i => e.injective.ne (hox i)) (fun i => e.injective.ne (hoy i))
    (e.injective.ne hou) (e.injective.ne hov)
  refine ⟨_, π, (ltCmpWord_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).le, hπ, ?_⟩
  intro x z hx
  rw [hs z (fun i => (hx _).trans (hz x i)) ((hx _).trans (hu x)) ((hx _).trans (hv x))]
  constructor
  · intro i
    by_cases hi : i = out
    · subst i
      simp only [Function.update_self, Function.comp_def, hx, h₁]
    · rw [Function.update_of_ne (e.injective.ne hi), hx, h₂ x i hi]
  · intro j hj
    rw [Function.update_of_ne (show j ≠ e out from fun h => hj ⟨out, h.symm⟩)]

variable {L N q d : ℕ}

/-- Separate constructors keep wire disjointness local to the circuit proof. -/
inductive Wire (L N q d : ℕ)
  | bank : Fin L → Wire L N q d
  | idx : Fin q → Wire L N q d
  | flag : Fin N → Wire L N q d
  | count : Fin d → Wire L N q d
  | aux : Fin (2*L + N + d + 8) → Wire L N q d
  | mask : Fin L → Wire L N q d
  | sel : Fin L → Wire L N q d
  | pad : Fin L → Wire L N q d
  | over : Fin L → Wire L N q d
  | bad : Fin L → Wire L N q d
  | zero | one | tmp | spare | valid | small
  deriving DecidableEq

structure Reg (L N q d : ℕ) where
  bank : QubitVec L
  idx : QubitVec q
  flag : QubitVec N := 0
  count : QubitVec d := 0
  mask : QubitVec L := 0
  sel : QubitVec L := 0
  pad : QubitVec L := 0
  over : QubitVec L := 0
  bad : QubitVec L := 0
  one : Qubit := 0
  tmp : Qubit := 0
  valid : Qubit := 0
  small : Qubit := 0

def Reg.get (r : Reg L N q d) : Wire L N q d → Qubit
  | .bank i => r.bank i
  | .idx i => r.idx i
  | .flag i => r.flag i
  | .count i => r.count i
  | .mask i => r.mask i
  | .sel i => r.sel i
  | .pad i => r.pad i
  | .over i => r.over i
  | .bad i => r.bad i
  | .one => r.one
  | .tmp => r.tmp
  | .valid => r.valid
  | .small => r.small
  | _ => 0

abbrev Go (r r' : X → Reg L N q d) (n : ℕ) := Reach (Reg.get ∘ r) (Reg.get ∘ r') n

def ax (h : k ≤ 2*L + N + d + 8) (i : Fin k) : Wire L N q d :=
  .aux (i.castLE h)

theorem ax_inj (h : k ≤ 2*L + N + d + 8) :
    Function.Injective (ax (q:=q) (L:=L) (N:=N) (d:=d) h) := by
  intro i j hij
  simpa [ax, Fin.ext_iff] using hij

def bit (p : Prop) [Decidable p] : Qubit := if p then 1 else 0

@[simp] theorem bit_eq_one (p : Prop) [Decidable p] : bit p = 1 ↔ p := by
  simp [bit]

@[simp] theorem bit_eq_zero (p : Prop) [Decidable p] : bit p = 0 ↔ ¬p := by
  simp [bit]


