module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
public import OSR.Toolkit.ReductionScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public noncomputable section

/-! # Two affine square roots with arbitrary determinant

Only the scale `b` of the substitution needs to be positive. The radicand in
its residual is `b` times the second radicand in the source, not the determinant.


At `x = 0`, both roots are `1` for `a = c = 1`; `b = 1`, `d = 2`
makes the determinant negative without affecting the substitution.

The proof differentiates the written square-root substitution and its
residual separately. It retains positivity of `b` because the formula
uses the reciprocal of its square root over ℝ.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written substitution with only its positive square-root scale. -/
def rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant : CalculusRule := { rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution with
  id := "integration.rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:23"
  conditions := [.gt (.var "b") (.int 0)] }

local notation "sqrtChart" => rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant

theorem rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant_holds_of_laws
    [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" (sqrtChart).conditions (sqrtChart).body (sqrtChart).result (sqrtChart).integrals (sqrtChart).substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable sqrtChart))
    (derivative% (ruleForSubstitutedIntegrand sqrtChart)) rfl rfl (by decide) fun env hc t hF _ => ?_
  simp only [rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant, rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  obtain ⟨⟨hA, hC⟩, hprod⟩ := hF
  have ha := left_ne_zero_of_mul hprod
  have hc' := right_ne_zero_of_mul hprod
  have sa := L.root_sq _ hA
  have sc := L.root_sq _ hC
  have na : a + b * t ≠ 0 := sa ▸ pow_ne_zero 2 ha
  have nc : c + d * t ≠ 0 := sc ▸ pow_ne_zero 2 hc'
  obtain ⟨hb, nb⟩ := L.root_of_pos _ hc
  have sb := L.root_sq _ hb
  have rb : I.root b 2 ≠ 0 := fun h => nb (by rw [← sb, h, zero_pow two_ne_zero])
  have e : b * c + -1 * a * d + d * I.root (a + b * t) 2 ^ 2 = b * (c + d * t) := by
    rw [sa]
    ring
  rw [e, S.root _ _ hc hC]
  -- A negative half-power detects definedness of the rescaled square root.
  have hd := S.scale b (c + d * t) (-(2 : 𝕜)⁻¹) (.inr hc) nb (L.root_pow _ _ hC nc)
  have hd' := L.root_of_half _ _ 0 hd (by simp)
  refine ⟨⟨hA, na⟩, ⟨⟨hd', mul_ne_zero rb hc'⟩, mul_ne_zero nb nc⟩, ⟨hb, rb⟩, ?_⟩
  generalize I.root (a + b * t) 2 = u at *
  generalize I.root (c + d * t) 2 = v at *
  generalize I.root b 2 = w at *

  rw [← sa, ← sb]
  field_simp

theorem rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant_holds_real :
    (sqrtChart).HoldsForAllExponents .real :=
  rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant_holds_complex :
    (sqrtChart).HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant_holds_of_laws InterpretationLaws.complex .complex

/-- At `x = 0`, the determinant is negative and both source roots are positive. -/
theorem rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant_instance_real :
    let env : String → ℝ := fun k => if k = "d" then 2 else 1
    (∀ c ∈ rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant.body := by
  norm_num [rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant, rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Toolkit.productExpression,
    integerExpression, powerExpression, rootExpression, Toolkit.sumExpression, variableExpression, intValue?_eq_some_iff]

/-- At `x = 0`, the determinant is negative and both source roots are positive. -/
theorem rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant_instance_complex :
    let env : String → ℂ := fun k => if k = "d" then 2 else 1
    (∀ c ∈ rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 0) rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant.body := by
  norm_num [rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitutionAtEveryDeterminant, rubi01_01_01_02Version4_16Rule023OneOverTwoSqrtsOfLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Toolkit.productExpression,
    integerExpression, powerExpression, rootExpression, Toolkit.sumExpression, variableExpression, Complex.mem_slitPlane_iff, Complex.cpow_natCast, Complex.cpow_zero, complex_sqrt_one, intValue?_eq_some_iff]

end OSR.Rubi
