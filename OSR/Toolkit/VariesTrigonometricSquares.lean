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

variable {E : Ext ℂ} {t a b : ℂ}

local notation "J" => Interp.complex.withExt E

/-- The square of a function that varies and is differentiable near the point. -/
theorem Varies.square {y : ℂ → ℂ} (hy : Varies t y) (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ y v) :
    Varies t fun v => y v ^ 2 :=
  (varies_quadratic (b := 0) (c := 1) hy hd (.inr one_ne_zero)).congr fun v => by ring

theorem varies_sine_square (hb : b ≠ 0) : Varies t fun v => (J).sin (a + b * v) ^ 2 :=
  (varies_sine hb).square <| .of_forall fun v =>
    ((Complex.hasDerivAt_sin _).comp v (hasDerivAt_phase a b v)).differentiableAt

theorem varies_cosine_square (hb : b ≠ 0) : Varies t fun v => (J).cos (a + b * v) ^ 2 :=
  (varies_cosine hb).square <| .of_forall fun v =>
    ((Complex.hasDerivAt_cos _).comp v (hasDerivAt_phase a b v)).differentiableAt

theorem varies_tangent_square (hb : b ≠ 0) (hd : ∀ᶠ v in 𝓝 t, (J).tanDefined (a + b * v)) :
    Varies t fun v => (J).tan (a + b * v) ^ 2 :=
  (varies_tangent hb hd).square <| hd.mono fun v hv =>
    ((FnDeriv.tan (FunCalc.complexWith E) hv rfl).1.comp v
      (hasDerivAt_phase a b v)).differentiableAt

theorem varies_cotangent_square (hb : b ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, (J).fnDefined .cot (a + b * v)) :
    Varies t fun v => (J).fn .cot (a + b * v) ^ 2 :=
  (varies_cotangent hb hd).square <| hd.mono fun v hv =>
    ((FnDeriv.cot (FunCalc.complexWith E) hv rfl).1.comp v
      (hasDerivAt_phase a b v)).differentiableAt

theorem varies_secant_square (hb : b ≠ 0) (hd : ∀ᶠ v in 𝓝 t, (J).fnDefined .sec (a + b * v)) :
    Varies t fun v => (J).fn .sec (a + b * v) ^ 2 :=
  (varies_secant hb hd).square <| hd.mono fun v hv =>
    ((FnDeriv.sec (FunCalc.complexWith E) hv rfl).1.comp v
      (hasDerivAt_phase a b v)).differentiableAt

theorem varies_cosecant_square (hb : b ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, (J).fnDefined .csc (a + b * v)) :
    Varies t fun v => (J).fn .csc (a + b * v) ^ 2 :=
  (varies_cosecant hb hd).square <| hd.mono fun v hv =>
    ((FnDeriv.csc (FunCalc.complexWith E) hv rfl).1.comp v
      (hasDerivAt_phase a b v)).differentiableAt

end OSR.Toolkit
