module

public import OSR.Interp
import OSR.FractionalPower.Semantics
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Section 1.2.3.3: the integers that the real numbers -1, 2, and -2 stand for. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

theorem Section01_02_03_03.real_toInt_neg_one : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by
  simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)

theorem Section01_02_03_03.real_toInt_two : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by
  simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2

theorem Section01_02_03_03.real_toInt_neg_two : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by
  simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)

end

end OSR.Rubi
