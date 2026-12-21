import WUP.ADAPTGradients.Interior

/-! Exact counts and uniform quartic bounds for J.1 and L.2. -/
namespace WUP.ADAPTGradients

/-- Split the square into its diagonal and two oriented triangles. -/
theorem card_strictPair_twice (m : ℕ) :
    2 * Fintype.card (StrictPair m) + m = m ^ 2 := by
  let e : Fin m × Fin m ≃ Fin m ⊕ StrictPair m ⊕ StrictPair m :=
    { toFun := fun (i,j) => if h : i < j then .inr (.inl ⟨(i,j),h⟩)
        else if k : j < i then .inr (.inr ⟨(j,i),k⟩) else .inl i
      invFun := fun x => match x with
        | .inl i => (i,i)
        | .inr (.inl p) => p.val
        | .inr (.inr p) => p.val.swap
      left_inv := by
        rintro ⟨i,j⟩
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h]
        · simp
        · simp [h, not_lt.mpr h.le]
      right_inv := by
        rintro (i | ⟨⟨i,j⟩,h⟩ | ⟨⟨i,j⟩,h⟩)
        · simp
        · simp [h]
        · simp [h, not_lt.mpr h.le] }
  have h := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin] at h
  rw [sq]
  omega

abbrev SplitExcPool (o v : ℕ) :=
  (Fin o × Fin v) ⊕ (StrictPair o × StrictPair v)

theorem card_splitExcPool (o v : ℕ) :
    Fintype.card (SplitExcPool o v) =
      o * v + (o * (o - 1) / 2) * (v * (v - 1) / 2) := by
  have h (m : ℕ) : Fintype.card (StrictPair m) = m * (m - 1) / 2 := by
    have ht := card_strictPair_twice m
    rw [Nat.mul_sub, mul_one, ← sq]
    omega
  simp [SplitExcPool, Fintype.card_sum, Fintype.card_prod, h]

/-- A fixed balance factor C works uniformly over both sectors. -/
theorem card_splitExcPool_quartic (o v C : ℕ) (ho : 2 ≤ o) (hv : 2 ≤ v)
    (h₁ : o + v ≤ C * o) (h₂ : o + v ≤ C * v) :
    (o + v)^4 ≤ 16 * C^4 * Fintype.card (SplitExcPool o v) ∧
    Fintype.card (SplitExcPool o v) ≤ 2 * (o + v)^4 := by
  have h (m : ℕ) (hm : 2 ≤ m) : m^2 ≤ 4 * Fintype.card (StrictPair m) := by
    have ht := card_strictPair_twice m
    nlinarith
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  constructor
  · calc
      _ = (o + v)^2 * (o + v)^2 := by ring
      _ ≤ (C * o)^2 * (C * v)^2 := Nat.mul_le_mul (Nat.pow_le_pow_left h₁ 2)
        (Nat.pow_le_pow_left h₂ 2)
      _ = C^4 * (o^2 * v^2) := by ring
      _ ≤ C^4 * ((4 * Fintype.card (StrictPair o)) * (4 * Fintype.card (StrictPair v))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (h o ho) (h v hv))
      _ ≤ _ := by ring_nf; omega
  · have hh := Nat.mul_le_mul (card_strictPair_le o) (card_strictPair_le v)
    have hle : o*v ≤ (o*v)^2 := by nlinarith [show 1 ≤ o*v by exact Nat.one_le_iff_ne_zero.mpr (by positivity)]
    have hh' : o*v ≤ (o+v)^2 := by nlinarith
    nlinarith [Nat.pow_le_pow_left hh' 2]

theorem card_occVirExcitation_quartic (m : ℕ) (hm : 2 ≤ m) :
    m^4 ≤ 16 * Fintype.card (OccVirExcitation m) ∧
    Fintype.card (OccVirExcitation m) ≤ 2 * m^4 := by
  constructor
  · rw [Fintype.card_congr (occVirExcitationEquiv m)]
    have h := (card_splitExcPool_quartic m m 2 hm hm (by omega) (by omega)).1
    change m^4 ≤ 16 * Fintype.card (SplitExcPool m m)
    nlinarith only [h]
  · have h : m ≤ m^2 := by nlinarith
    nlinarith [card_occVirExcitation_le m, Nat.pow_le_pow_left h 2]

theorem padFullPool_exact_length {m : ℕ} (L : List (OccVirExcitation m × ℝ))
    (h : (L.map Prod.fst).Nodup) :
    (padFullPool L).length = m*m + (m*(m-1)/2)^2 := by
  rw [padFullPool_length L h, Fintype.card_congr (occVirExcitationEquiv m), sq]
  exact card_splitExcPool m m

/-- J.1 with the actual fresh-wire compiler and zero-angle suffix. -/
theorem elimRepsAux_pad_quartic {m₀ : ℕ} (prog : List (DualRailPrim m₀))
    (hp : 0 < prog.length) {C : ℕ} (hw : m₀ ≤ C * prog.length) :
    let m := m₀ + 4 * prog.length
    let st := WireState.init m₀ m (by dsimp [m]; omega)
    let L := (elimRepsAux st prog (by dsimp [m, st, WireState.init]; omega)).1
    16 * prog.length^4 ≤ (padFullPool L).length ∧
    (padFullPool L).length ≤ 2 * (C + 4)^4 * prog.length^4 := by
  intro m st L
  have hd : (L.map Prod.fst).Nodup :=
    (elimRepsAux_props prog st (by dsimp [m, st, WireState.init]; omega)).2.2.2.1
  rw [padFullPool_length L hd]
  obtain ⟨h₁,h₂⟩ := card_occVirExcitation_quartic m (by dsimp [m]; omega)
  have hl : 4 * prog.length ≤ m := by dsimp [m]; omega
  have hu : m ≤ (C + 4) * prog.length := by rw [add_mul]; dsimp [m]; omega
  constructor
  · nlinarith only [h₁, Nat.pow_le_pow_left hl 4]
  · nlinarith only [h₂, Nat.pow_le_pow_left hu 4]


/-- The logarithmic parameter bounds used by J.1 suffice for uniform constants. -/
theorem primCircuitOfList_pad_quartic {l k M : ℕ} (hl : 0 < l)
    (cs : Fin M → Fin (4 * k) → GaloisField 2 l)
    (hM : 0 < M) (hlog : 220 ≤ Real.log M)
    (hl' : (l : ℝ) ≤ 10 * Real.log M) (hk : (k : ℝ) ≤ 2 * Real.log M) :
    let prog := primCircuitOfList hl cs
    let m := logicalPairs l k + 4 * prog.length
    let st := WireState.init (logicalPairs l k) m (by dsimp [m]; omega)
    let L := (elimRepsAux st prog (by dsimp [m, st, WireState.init]; omega)).1
    16 * prog.length^4 ≤ (padFullPool L).length ∧
    (padFullPool L).length ≤ 2 * (400 + 4)^4 * prog.length^4 := by
  have hlen := primCircuitOfList_length_ge hl cs
  apply elimRepsAux_pad_quartic _ (hM.trans_le hlen) (C := 400)
  apply le_trans _ (Nat.mul_le_mul_left 400 hlen)
  have hw : logicalPairs l k ≤ (4*k+4)*l+4 := by
    dsimp only [logicalPairs, WUP.LowerBounds.hornerQubits]
    linarith only [Nat.sub_le (2*l) 1]
  have hw' : (logicalPairs l k : ℝ) ≤ (4*(k : ℝ)+4)*l+4 := by exact_mod_cast hw
  have hq : (logicalPairs l k : ℝ) ≤ 100 * (Real.log M)^2 := by
    nlinarith only [hw', hk, hl', Nat.cast_nonneg (α := ℝ) l,
      Nat.cast_nonneg (α := ℝ) k, hlog]
  have he : Real.exp (Real.log M / 2) ^ 2 = (M : ℝ) := by
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log (by positivity)]
  have hs := pow_le_pow_left₀ (show 0 ≤ Real.log M / 2 by linarith)
    (show Real.log M / 2 ≤ Real.exp (Real.log M / 2) by
      linarith only [Real.add_one_le_exp (Real.log M / 2)]) 2
  have hbound : (logicalPairs l k : ℝ) ≤ 400 * (M : ℝ) := by nlinarith only [he,hs,hq]
  exact_mod_cast hbound

end WUP.ADAPTGradients
