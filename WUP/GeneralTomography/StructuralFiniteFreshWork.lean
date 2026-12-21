import WUP.GeneralTomography.StructuralFiniteFreshTables
import WUP.GeneralTomography.StructuralSpaceSimWork

/-! Integer table construction, entry generation and finite synthesis of the two reusable PREP tables in H.5. -/
noncomputable section
namespace WUP.GeneralTomography.SynthesisWork
open WUP.Foundations WUP.BlockEncoding

def finiteFreshWork (p q_bit b B m num den r : ℕ) : ℕ :=
  prepWork p (bitWeightNat b B q_bit) + prepWork p (taylorPrepWeight m num (den*r)) +
    freshTableCap q_bit b B m den r

theorem finiteFreshWork_le (A : ℕ) :
    ∃ D : ℕ, ∀ {p q_bit b B m num den r : ℕ} (R : ℝ),
      1024 ≤ R → 1 ≤ p → (p:ℝ) ≤ R^A → (2:ℝ)^q_bit ≤ R^A →
      (b:ℝ) ≤ R^A → B+1 ≤ 2^q_bit → (m:ℝ) ≤ R^A → (r:ℝ) ≤ R^A →
      (Nat.clog 2 den :ℝ) ≤ R^A → 0 < den → 0 < r → |((num:ℝ)/den)/r| ≤ 1/2 →
      (finiteFreshWork p q_bit b B m num den r : ℝ) ≤ R^D := by
  obtain ⟨D₁,h₁⟩ := prepWork_le_R_pow (A+1)
  obtain ⟨D₂,h₂⟩ := finiteSimWork_le A
  refine ⟨max (max D₁ D₂) (A*9+5) + 1, ?_⟩
  intro p q_bit b B m num den r R hR hp hpR hq hb hB hm hr hd hd0 hr0 hle
  have h1 : 1 ≤ R := by linarith
  have h2 : 2 * R^A ≤ R^(A+1) := by rw [pow_succ, mul_comm]; gcongr; linarith
  have ha : R^A ≤ R^(A+1) := pow_le_pow_right₀ h1 (by omega)
  obtain ⟨_,_,_,hlog⟩ := bitWeight_spec b B q_bit hB
  have hlog' := (Nat.cast_le (α := ℝ)).mpr hlog
  have hB' : (B : ℝ)+1 ≤ 2^q_bit := by exact_mod_cast hB
  push_cast at hlog'
  have hv := h₁ (bitWeightNat b B q_bit) R hR hp (hpR.trans ha) (hq.trans ha) (by linarith)
  have hw := h₂ (num := num) R hR hp hpR hm hr hd hd0 hr0 (by rw [neg_div,neg_div,abs_neg]; exact hle)
  have hcap := freshTableCap_le hR hq hb hB hm hr hd
  let E := max (max D₁ D₂) (A*9+5)
  rw [finiteFreshWork, Nat.cast_add, Nat.cast_add, pow_succ R (max (max D₁ D₂) (A*9+5))]
  calc
    _ ≤ R^E + R^E + R^E :=
      add_le_add (add_le_add (hv.trans (pow_le_pow_right₀ h1 (by unfold E; omega)))
        (hw.trans (pow_le_pow_right₀ h1 (by unfold E; omega))))
        (hcap.trans (pow_le_pow_right₀ h1 (by unfold E; omega)))
    _ = R^E * 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end WUP.GeneralTomography.SynthesisWork
