import WUP.Paper.MainPauli
import WUP.Paper.MainGeneral

/-!
# The One and the Many

Use Go to Definition on the two names below to see the statements and proofs.
Each protocol is fixed before the input state is quantified.
The full index, including the appendix results, is in `Paper.lean`.
-/

-- Theorem 1. Arbitrary Pauli lists.
#check WUP.Paper.main_pauli
#print axioms WUP.Paper.main_pauli

-- Theorem 2. Retained and fresh protocols for circuit observables.
#check WUP.Paper.main_general
#print axioms WUP.Paper.main_general
