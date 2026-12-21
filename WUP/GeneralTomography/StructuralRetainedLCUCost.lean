import WUP.GeneralTomography.StructuralRetainedFlag
import WUP.GeneralTomography.StructuralSpaceH8Core

noncomputable section
namespace WUP.GeneralTomography
open WUP.Foundations

def retainedLCUCost (fsk : FiniteSynthSpec) (p G H : ℕ) :=
  ctrlLocalGateCount fsk p + ((2*G+100) + (ctrlLocalGateCount fsk p +
    ((2*H+100) + ctrlLocalGateCount fsk p)))

def retainedLCUErr (p : ℕ) (δ ε : ℝ) : ℝ :=
  2^(-(p:ℝ)) + (2*δ + (2^(-(p:ℝ)) + (2*ε + 2^(-(p:ℝ)))))

abbrev retainedDecAnc (M P N q : ℕ) := retainedFlagWork M P N q + N + 1

def retainedDecCost (fsk : FiniteSynthSpec) (p M P N q : ℕ) :=
  retainedFlagCost M P N q * ctrlCTGateMaxLen fsk p +
    ((N+1) * ctrlLocalGateCount fsk p + retainedFlagCost M P N q * ctrlCTGateMaxLen fsk p)

def retainedDecErr (p M P N q : ℕ) : ℝ :=
  (retainedFlagCost M P N q : ℝ) * 2^(-(p:ℝ)) +
    (((N:ℝ)+1) * 2^(-(p:ℝ)) + (retainedFlagCost M P N q : ℝ) * 2^(-(p:ℝ)))

abbrev retainedCounterAnc (M P N q : ℕ) :=
  (1+retainedDecAnc M P N q) + (1+retainedDecAnc M P N q) + 1

def retainedCounterCost (fsk : FiniteSynthSpec) (p M P N q : ℕ) :=
  retainedLCUCost fsk p (retainedDecCost fsk p M P N q) (retainedDecCost fsk p M P N q)

def retainedCounterErr (p M P N q : ℕ) :=
  retainedLCUErr p (retainedDecErr p M P N q) (retainedDecErr p M P N q)

end WUP.GeneralTomography
