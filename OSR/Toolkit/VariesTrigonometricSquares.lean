module

public import OSR.Toolkit.BranchCuts
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.VariesQuadratic

@[expose] public section

/-! # Squares of trigonometric functions vary -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {E : HeadInterpretation ℂ} {t a b : ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E

/-- The square of a function that varies and is differentiable near the point. -/
theorem HasNonzeroDerivativeNear.square {y : ℂ → ℂ} (hy : HasNonzeroDerivativeNear t y) (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ y v) :
    HasNonzeroDerivativeNear t fun v => y v ^ 2 :=
  (hasNonzeroDerivativeNear_quadratic (b := 0) (c := 1) hy hd (.inr one_ne_zero)).congr fun v => by ring

theorem hasNonzeroDerivativeNear_sine_square (hb : b ≠ 0) : HasNonzeroDerivativeNear t fun v => (J).sin (a + b * v) ^ 2 :=
  (hasNonzeroDerivativeNear_sine hb).square <| .of_forall fun v =>
    ((Complex.hasDerivAt_sin _).comp v (FractionalPower.hasDerivAt_const_add_const_mul a b v)).differentiableAt

theorem hasNonzeroDerivativeNear_cosine_square (hb : b ≠ 0) : HasNonzeroDerivativeNear t fun v => (J).cos (a + b * v) ^ 2 :=
  (hasNonzeroDerivativeNear_cosine hb).square <| .of_forall fun v =>
    ((Complex.hasDerivAt_cos _).comp v (FractionalPower.hasDerivAt_const_add_const_mul a b v)).differentiableAt

theorem hasNonzeroDerivativeNear_tangent_square (hb : b ≠ 0) (hd : ∀ᶠ v in 𝓝 t, (J).tanDefined (a + b * v)) :
    HasNonzeroDerivativeNear t fun v => (J).tan (a + b * v) ^ 2 :=
  (hasNonzeroDerivativeNear_tangent hb hd).square <| hd.mono fun v hv =>
    ((FunctionHasDerivativeAt.tan (TrigAndExpLaws.complexWithHeads E) hv rfl).1.comp v
      (FractionalPower.hasDerivAt_const_add_const_mul a b v)).differentiableAt

theorem hasNonzeroDerivativeNear_cotangent_square (hb : b ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, (J).fnDefined .cot (a + b * v)) :
    HasNonzeroDerivativeNear t fun v => (J).fn .cot (a + b * v) ^ 2 :=
  (hasNonzeroDerivativeNear_cotangent hb hd).square <| hd.mono fun v hv =>
    ((FunctionHasDerivativeAt.cot (TrigAndExpLaws.complexWithHeads E) hv rfl).1.comp v
      (FractionalPower.hasDerivAt_const_add_const_mul a b v)).differentiableAt

theorem hasNonzeroDerivativeNear_secant_square (hb : b ≠ 0) (hd : ∀ᶠ v in 𝓝 t, (J).fnDefined .sec (a + b * v)) :
    HasNonzeroDerivativeNear t fun v => (J).fn .sec (a + b * v) ^ 2 :=
  (hasNonzeroDerivativeNear_secant hb hd).square <| hd.mono fun v hv =>
    ((FunctionHasDerivativeAt.sec (TrigAndExpLaws.complexWithHeads E) hv rfl).1.comp v
      (FractionalPower.hasDerivAt_const_add_const_mul a b v)).differentiableAt

theorem hasNonzeroDerivativeNear_cosecant_square (hb : b ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, (J).fnDefined .csc (a + b * v)) :
    HasNonzeroDerivativeNear t fun v => (J).fn .csc (a + b * v) ^ 2 :=
  (hasNonzeroDerivativeNear_cosecant hb hd).square <| hd.mono fun v hv =>
    ((FunctionHasDerivativeAt.csc (TrigAndExpLaws.complexWithHeads E) hv rfl).1.comp v
      (FractionalPower.hasDerivAt_const_add_const_mul a b v)).differentiableAt

end OSR.Toolkit
