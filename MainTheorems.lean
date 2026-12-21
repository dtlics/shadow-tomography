import WUP.PauliTomography.UniformPulseTracedTotal
import WUP.GeneralTomography.TracedMainGeneral

/-!
# The One and the Many

Open this file in Lean and use Go to Definition on either name below.
The two statements quantify over the input state after the protocol is fixed.
-/

-- Theorem 1. Arbitrary Pauli lists.
#check WUP.PauliTomography.UniformPublic.main_uniform_total_traced
#print axioms WUP.PauliTomography.UniformPublic.main_uniform_total_traced

-- Theorem 2. Retained and fresh protocols for circuit observables.
#check WUP.GeneralTomography.thm_main_general_traced
#print axioms WUP.GeneralTomography.thm_main_general_traced
