import WUP.Paper.PointerCompile

/-!
# Physical readout of the pointer register

Use the whole workspace as the Kraus index. On the ideal circuit only
clean count and carry words and actual bin outputs occur. Decoding all
other words to the first bin also defines a complete readout channel on
the approximating circuit, where those words need not have zero weight.
-/
noncomputable section
namespace WUP.NoisyAverages

open WUP.Foundations Matrix

variable {N r d : ℕ}

abbrev ReadLabel (N r : ℕ) :=
  PrepLabel (Fin (N + 2*r) × Bool) (prepPadding ((N + 2*r)*2))
abbrev ReadAux (N r : ℕ) :=
  (QubitVec (prepWidth N) × ReadLabel N r) × QubitVec (prepWidth N)

def readLayout (N r d : ℕ) : (ReadAux N r × QubitVec d) ≃ pointerSystem N r d :=
  (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (layout (prepWidth N) (binEncoding (N+2*r)))
      (joinRegisters (prepWidth N) d)).trans (joinRegisters (pointerBits N r) _))

def readInit (N r : ℕ) : ReadAux N r := ((0, .inl none), 0)

def readOut (N r : ℕ) (z : Fin (N+2*r) × Bool) : ReadAux N r :=
  ((0, .inl (some z)), 0)

def readBin (N : ℕ) {r : ℕ} (hr : 0 < r) (a : ReadAux N r) : Fin (N+2*r) :=
  match a.1.2 with
  | .inl (some z) => z.1
  | _ => ⟨0, by omega⟩

def readEmbed (N r d : ℕ) (a : ReadAux N r) : Matrix (pointerSystem N r d) (QubitVec d) ℂ :=
  Matrix.of fun y x => if y = readLayout N r d (a,x) then 1 else 0

def readV (N r : ℕ) (T : Matrix (QubitVec d) (QubitVec d) ℂ) :=
  readEmbed N r d (readInit N r) * T

def readK (N r : ℕ) (T : Matrix (QubitVec d) (QubitVec d) ℂ) (a : ReadAux N r) :=
  Tᴴ * (readEmbed N r d a)ᴴ

lemma readEmbed_iso (N r d : ℕ) (a : ReadAux N r) :
    (readEmbed N r d a)ᴴ * readEmbed N r d a = 1 := by
  ext x y
  simp [Matrix.mul_apply, readEmbed, (readLayout N r d).injective.eq_iff, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    rfl
  · simp [h, Ne.symm h]

lemma readEmbed_complete (N r d : ℕ) :
    ∑ a, readEmbed N r d a * (readEmbed N r d a)ᴴ = 1 := by
  ext x y
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.mul_apply, readEmbed, Matrix.of_apply, Matrix.conjTranspose_apply,
    apply_ite star, star_one, star_zero]
  rw [← Fintype.sum_prod_type' (f := fun a i =>
    (if x = readLayout N r d (a,i) then (1:ℂ) else 0) *
    (if y = readLayout N r d (a,i) then (1:ℂ) else 0))]
  exact ((readLayout N r d).sum_comp (fun z =>
    (if x = z then (1:ℂ) else 0) * (if y = z then (1:ℂ) else 0))).trans (by
      simp)

theorem readV_iso (N r : ℕ) (T : Matrix (QubitVec d) (QubitVec d) ℂ)
    (hT : T ∈ Matrix.unitaryGroup (QubitVec d) ℂ) :
    (readV N r T)ᴴ * readV N r T = 1 := by
  rw [readV, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ T,
    readEmbed_iso, Matrix.one_mul]
  exact Matrix.mem_unitaryGroup_iff'.mp hT

theorem readK_complete (N r : ℕ) (T : Matrix (QubitVec d) (QubitVec d) ℂ)
    (hT : T ∈ Matrix.unitaryGroup (QubitVec d) ℂ) :
    ∑ a, (readK N r T a)ᴴ * readK N r T a = 1 := by
  have hu : T * Tᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hT
  simp only [readK, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc T Tᴴ, hu, Matrix.one_mul]
  exact readEmbed_complete N r d

lemma readBlock (f : Fin N → Fin d) (r : ℕ) (a : ReadAux N r) :
    (readEmbed N r d a)ᴴ * pointerIdeal f r * readEmbed N r d (readInit N r) =
      Matrix.of fun x y => pointerIdeal f r (readLayout N r d (a,x))
        (readLayout N r d (readInit N r,y)) := by
  ext x y
  simp [Matrix.mul_apply, readEmbed]

lemma readProduct (f : Fin N → Fin d) (r : ℕ) (T : Matrix (QubitVec d) (QubitVec d) ℂ)
    (a : ReadAux N r) :
    readK N r T a * pointerIdeal f r * readV N r T =
      Tᴴ * Matrix.of (fun x y => pointerIdeal f r (readLayout N r d (a,x))
        (readLayout N r d (readInit N r,y))) * T := by
  rw [← readBlock]
  simp only [readK, readV, Matrix.mul_assoc]

lemma readProduct_valid (f : Fin N → Fin d) (r : ℕ)
    (T : Matrix (QubitVec d) (QubitVec d) ℂ) (z : Fin (N+2*r) × Bool) :
    readK N r T (readOut N r z) * pointerIdeal f r * readV N r T = circuitBlock f r T z := by
  rw [readProduct]
  rfl

lemma readProduct_invalid (f : Fin N → Fin d) (r : ℕ)
    (T : Matrix (QubitVec d) (QubitVec d) ℂ) (a : ReadAux N r)
    (ha : ∀ z, a ≠ readOut N r z) :
    readK N r T a * pointerIdeal f r * readV N r T = 0 := by
  have hz : Matrix.of (fun x y => pointerIdeal f r (readLayout N r d (a,x))
        (readLayout N r d (readInit N r,y))) = 0 := by
    ext x y
    rw [Matrix.of_apply, Matrix.zero_apply]
    by_contra h
    change pointerIdeal f r (readLayout N r d (a,x))
      (packed (0 : QubitVec (prepWidth N)) (blankPointer N r) y) ≠ 0 at h
    rw [blankPointer_zero] at h
    obtain ⟨z,hz⟩ := pointer_clean_output f y _ h
    apply ha z
    change readLayout N r d (a,x) = readLayout N r d (readOut N r z,y) at hz
    exact congrArg Prod.fst ((readLayout N r d).injective hz)
  rw [readProduct, hz, Matrix.mul_zero, Matrix.zero_mul]


/-- The physical readout, after decoding, is exactly the finite instrument. -/
theorem readStep_eq (f : Fin N → Fin d) (hr : 0 < r)
    (T : Matrix (QubitVec d) (QubitVec d) ℂ) (_hT : T ∈ Matrix.unitaryGroup (QubitVec d) ℂ)
    (ρ : Matrix (QubitVec d) (QubitVec d) ℂ) (i : Fin (N+2*r)) :
    (∑ a ∈ Finset.univ.filter (fun a => readBin N hr a = i),
      (readK N r T a * pointerIdeal f r * readV N r T) * ρ *
        (readK N r T a * pointerIdeal f r * readV N r T)ᴴ) = circuitStep f r T ρ i := by
  let g := fun q : Bool => readOut N r (i,q)
  have hg : Function.Injective g := by
    intro a b h
    simpa [g, readOut] using h
  have hs : Finset.univ.image g ⊆ Finset.univ.filter (fun a => readBin N hr a = i) := by
    intro a ha
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [← Finset.sum_subset hs, Finset.sum_image hg.injOn]
  · simp only [g, readProduct_valid, circuitStep]
  · intro a ha hn
    have hi : ∀ z, a ≠ readOut N r z := by
      rintro ⟨j,q⟩ rfl
      have he : j = i := (Finset.mem_filter.mp ha).2
      subst j
      exact hn (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)
    rw [readProduct_invalid f r T a hi, Matrix.zero_mul, Matrix.zero_mul]

end WUP.NoisyAverages
