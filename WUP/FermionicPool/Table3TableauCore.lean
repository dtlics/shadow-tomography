import WUP.FermionicPool.Table3TableauCoreBase
import WUP.FermionicPool.Table3TableauMaj
import WUP.FermionicPool.Table3TableauPivot

/-!
# Deterministic generation of a commuting-group measurement

The input is the list of support masks. The same finite computation emits
the circuit and both parts of the classical readout. Its resource bounds
hold on every input. Commutation is used only for the joint measurement law.
-/

namespace WUP.FermionicPool

open WUP.Foundations

variable {n k : ℕ}

/-- Compile the signed Majorana rows into one word, flip flags and parity masks. -/
def groupTableau (G : Fin k → Finset (Fin (2 * n))) : BitComp (GroupTableau.Output n k) :=
  GroupTableau.assemble (fun r => table3MajCompBit n (G r)) tableauDiag

/-- The bit count includes the row conversions, the common basis change and all sign XORs. -/
lemma groupTableau_steps_eq (G : Fin k → Finset (Fin (2 * n))) :
    (groupTableau G).steps =
      (∑ r, (table3MajCompBit n (G r)).steps) +
        ((tableauDiag fun r => (table3MajCompBit n (G r)).val.2).steps + k) :=
  GroupTableau.assemble_steps _ _

lemma groupTableau_steps (G : Fin k → Finset (Fin (2 * n))) :
    (groupTableau G).steps ≤ 10000000 * (n + k + 1)^7 :=
  GroupTableau.assemble_steps_le (fun r => table3MajCompBit n (G r)) tableauDiag
    (fun r => table3MajCompBit_steps n (G r)) tableauDiag_steps_le

/-- Every signed row is diagonalized exactly by this computed output. -/
theorem groupTableau_diag (G : Fin k → Finset (Fin (2 * n)))
    (hcomm : ∀ r s, majoranaWord n (G r) * majoranaWord n (G s) =
      majoranaWord n (G s) * majoranaWord n (G r)) :
    GroupTableau.Spec G (groupTableau G).val :=
  GroupTableau.assemble_spec G hcomm (fun r => table3MajCompBit n (G r)) tableauDiag
    (fun r => table3MajCompBit_val n (G r)) tableauDiag_spec

end WUP.FermionicPool
