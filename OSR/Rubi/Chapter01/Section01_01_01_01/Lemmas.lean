module

public import Mathlib.Analysis.Complex.Basic
import OSR.FractionalPower.Semantics
import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Section 1.1.1.1: a number near -1 has its square off the branch cut -/

namespace OSR.Rubi.Section01_01_01_01

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.FractionalPower.ConditionHoldsWithPowers _root_.OSR.FractionalPower.DefinedWithPowers _root_.OSR.FractionalPower.evalWithPowers _root_.OSR.FractionalPower.PowerExtension.real _root_.OSR.FractionalPower.PowerExtension.complex _root_.OSR.FieldInterpretation.real
  _root_.OSR.FieldInterpretation.complex Function.update _root_.OSR.Toolkit.variableTimesPowerMOfF _root_.OSR.Toolkit.xPowerTimesPowerPOfTrinomialInXPowerN
  _root_.OSR.Toolkit.powerPOfTrinomialInXPowerN _root_.OSR.Toolkit.xPower _root_.OSR.Toolkit.mPlusNExpression

theorem eventually_sq_mem_slitPlane_near_neg_one : ∀ᶠ x in 𝓝 (-1 : ℂ), x ^ 2 ∈ Complex.slitPlane :=
  (continuous_pow 2).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

end

end OSR.Rubi.Section01_01_01_01
