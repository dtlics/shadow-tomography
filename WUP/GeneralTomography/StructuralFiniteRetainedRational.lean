import WUP.GeneralTomography.StructuralFiniteRetainedSchedule
import WUP.GeneralTomography.StructuralSpaceLevelInput

namespace WUP.GeneralTomography
open PublicSchedule

/-- Public size parameter from a positive rational accuracy p/d. -/
def h3RationalSize (M n S p d : ℕ) :=
  ceilRatio (max (2*p) (M*(n+1)*S*d)) p

def h3RationalSchedule (M n S p d j : ℕ) :=
  h3Schedule M (levels p d) (h3RationalSize M n S p d) j

theorem h3RationalSize_eq {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (M n S : ℕ) :
    h3RationalSize M n S p d = h3Size M n S ((p:ℝ)/d) := by
  unfold h3RationalSize h3Size
  rw [← ceilRatio_spec _ _ hp]
  congr 1
  push_cast
  have he : (M:ℝ)*(n+1)*S / ((p:ℝ)/d) = (M:ℝ)*(n+1)*S*d / p := by field_simp
  rw [he]
  have hpos : 0 < (p:ℝ) := by positivity
  apply le_antisymm
  · rw [div_le_iff₀ hpos, max_le_iff]
    exact ⟨mul_le_mul_of_nonneg_right (le_max_left ..) hpos.le,
      (div_le_iff₀ hpos).mp (le_max_right ..)⟩
  · rw [max_le_iff, le_div_iff₀ hpos]
    exact ⟨le_max_left .., div_le_div_of_nonneg_right (le_max_right ..) hpos.le⟩

theorem h3RationalSchedule_eq {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (M n S j : ℕ) :
    h3RationalSchedule M n S p d j =
      h3Schedule M (peelingLevels ((p:ℝ)/d)) (h3Size M n S ((p:ℝ)/d)) j := by
  rw [h3RationalSchedule, levels_spec hp hd, h3RationalSize_eq hp hd]

theorem h3DyadicSchedule_eq (M n S b j : ℕ) :
    h3RationalSchedule M n S 1 (2^b) j =
      h3Schedule M (peelingLevels (1/(2:ℝ)^b)) (h3Size M n S (1/(2:ℝ)^b)) j := by
  simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
    h3RationalSchedule_eq (by decide : 0 < 1) (Nat.two_pow_pos b) M n S j

end WUP.GeneralTomography
