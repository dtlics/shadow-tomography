import WUP.PauliTomography.UniformAnswers

namespace WUP.PauliTomography.UniformPublic

noncomputable def decodeWords {M : ℕ} (D : ℕ) (a : Fin M → ℕ) (i : Fin M) : ℝ :=
  (((min (a i) (2*D) : ℕ) : ℝ) - (D : ℝ)) / D

end WUP.PauliTomography.UniformPublic
