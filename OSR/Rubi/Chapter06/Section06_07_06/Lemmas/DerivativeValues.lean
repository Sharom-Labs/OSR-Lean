module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Section 6.7.6: the value of a derivative, read from the proof that it is one. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

def Section06_07_06.derivativeValueOfHasDerivAt {f : ℝ → ℝ} {u t : ℝ} (_ : HasDerivAt f u t) : ℝ := u

end

end OSR.Rubi
