module

public import OSR.HeadSemantics

@[expose] public section

/-! # `ln|v|` over ℝ

RUBI writes `ln(v)`, which over ℝ has a value for `v > 0` only. `ln|v|` has the same derivative
`1/v` and a value for every `v ≠ 0`. -/

namespace OSR.Toolkit

open OSR

variable (E : HeadInterpretation ℝ) (v : ℝ)

theorem abs_defined_real : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .abs v := trivial

theorem ln_abs_real : (FieldInterpretation.real.withHeadInterpretation E).ln ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v) = Real.log v :=
  Real.log_abs v

theorem ln_defined_abs_real :
    (FieldInterpretation.real.withHeadInterpretation E).lnDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v) ↔ v ≠ 0 :=
  abs_pos

end OSR.Toolkit
