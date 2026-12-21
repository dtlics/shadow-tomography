import WUP.GeneralTomography.SharpRetainedH3Core
import WUP.GeneralTomography.CompiledSubroutines

open WUP.Foundations
namespace WUP.GeneralTomography
noncomputable section

def retainedBitEquiv : Bool ≃ Qubit where
  toFun b := if b then 1 else 0
  invFun q := decide (q = 1)
  left_inv b := by cases b <;> decide
  right_inv q := by fin_cases q <;> decide

def retainedBankEquiv (M P : ℕ) : BankBits M P ≃ QubitVec (M + P) :=
  Equiv.piCongrRight fun _ => retainedBitEquiv

@[simp] lemma retainedBankEquiv_zero (M P : ℕ) :
    retainedBankEquiv M P (zeroBankVec M P) = 0 := rfl

def retainedDataEquiv {X : Type} {d : ℕ} (e : X ≃ QubitVec d) (M P : ℕ) :
    X × (BankBits M P × BankBits M P) ≃ QubitVec (d + ((M + P) + (M + P))) :=
  (Equiv.prodCongr e ((Equiv.prodCongr (retainedBankEquiv M P) (retainedBankEquiv M P)).trans
    (splitAddEquiv (M + P) (M + P)))).trans (splitAddEquiv d _)

def retainedDomEquiv (B h : ℕ) (d : Type) : (Fin (B * h) → d) ≃ (Fin B → Fin h → d) where
  toFun x a b := x (finProdFinEquiv (a, b))
  invFun f idx := f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  left_inv x := funext fun idx => congrArg x (finProdFinEquiv.apply_symm_apply idx)
  right_inv f := funext fun a => funext fun b => by simp [finProdFinEquiv.symm_apply_apply]

def retainedFlatEquiv (k n : ℕ) : (Fin k → QubitVec n) ≃ QubitVec (k * n) :=
  (retainedDomEquiv k n Qubit).symm

def retainedBatchEquiv (B h K n : ℕ) :
    (Fin B → Fin h → Fin K → QubitVec n) ≃ QubitVec (B * h * (K * n)) :=
  (retainedDomEquiv B h (Fin K → QubitVec n)).symm.trans
    ((Equiv.piCongrRight fun _ => retainedFlatEquiv K n).trans (retainedFlatEquiv (B*h) (K*n)))

end
end WUP.GeneralTomography
