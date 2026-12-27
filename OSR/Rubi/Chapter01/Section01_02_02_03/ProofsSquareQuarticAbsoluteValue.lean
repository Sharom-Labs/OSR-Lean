module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules064To076OfQuarticPowerOverQuadraticBinomial
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # A square quartic under a real square root

When `b² = 4ac` and `c > 0`, the quartic is `c (x² + b/(2c))²`.
Taking its square root gives an absolute value, not a quotient by the root.
In particular this expansion is defined at double roots away from poles of
`1 / (d + e x²)`.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def squareQuarticShift : Expr :=
  .app2 .add (.pow (.var "x") (.int 2))
    (.app2 .mul (.var "b") (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))

def squareQuarticDiscriminant : Condition :=
  .eq (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c"))

/-- RUBI 4.17.3.0 1.2.2.3 #66, on the square-quartic locus, including double roots. -/
def rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionAbsoluteValueForm : CalculusRule :=
  { rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionAbsoluteValueForm"
    conditions := [squareQuarticDiscriminant, .gt (.var "c") (.int 0)]
    result := .app2 .mul (.app2 .root (.var "c") (.int 2)) (.var "I1")
    integrals := [("I1", .app2 .mul (.app1 .abs squareQuarticShift)
      (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))]
    description := "Rubi 4.17.3.0 1.2.2.3 #66, absolute value for a square quartic" }

/-- The expansion uses only arithmetic and the real square root. -/
def rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionAbsoluteValueForm.heads : List HeadSemantics := []

private theorem sqrt_quartic_eq_mul_abs {a b c x : ℝ} (hc : 0 < c) (h : b ^ 2 = 4 * a * c) :
    √(a + b * x ^ 2 + c * x ^ 4) = √c * |x ^ 2 + b * (2 * c)⁻¹| := by
  have hq : a + b * x ^ 2 + c * x ^ 4 = c * (x ^ 2 + b * (2 * c)⁻¹) ^ 2 := by
    field_simp
    linear_combination -h
  rw [hq, Real.sqrt_mul hc.le, Real.sqrt_sq_eq_abs]

set_option linter.unusedSimpArgs false in
theorem rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionAbsoluteValueForm_holds_real :
    rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionAbsoluteValueForm.HoldsForAllExponentsWithHeads
      rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionAbsoluteValueForm.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionAbsoluteValueForm,
    squareQuarticDiscriminant] at hc
  read_rule at hc
  obtain ⟨hdisc, hcpos⟩ := hc
  change 0 < env "c" at hcpos
  refine ⟨√(env "c"), .of_forall fun x hx => ?_⟩
  simp only [rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionAbsoluteValueForm,
    rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion, squareQuarticShift] at hx ⊢
  read_rule at hx ⊢
  refine ⟨⟨⟨mul_ne_zero two_ne_zero hcpos.ne', trivial⟩, hx.2⟩, ⟨by simp [intValue?_eq_some_iff], hcpos.le⟩, rfl, ?_⟩
  change √(env "c") * (|x ^ 2 + env "b" * (2 * env "c")⁻¹| * (env "d" + env "e" * x ^ 2)⁻¹) =
    √(env "a" + env "b" * x ^ 2 + env "c" * x ^ 4) * (env "d" + env "e" * x ^ 2)⁻¹
  rw [sqrt_quartic_eq_mul_abs hcpos hdisc, mul_assoc]

private def squareQuarticSample : String → ℝ
  | "a" | "c" => 1
  | "b" => -2
  | "d" | "e" => -1
  | _ => 0

/-- The rule has a nonzero instance at `x = 0`. At `x = 1`, where the quartic vanishes,
its residual integrand is defined as well. -/
private theorem square_quartic_absolute_value_form_applies_real :
    let r := rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionAbsoluteValueForm
    let env := squareQuarticSample
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ evalWithPowers I P env r.body ≠ 0 ∧
      ∀ i ∈ r.integrals, DefinedWithPowers I P (Function.update env "x" 1) i.2 := by
  simp only [rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansionAbsoluteValueForm,
    rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion,
    squareQuarticDiscriminant, squareQuarticShift, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [squareQuarticSample, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

/-- Merely deleting the discriminant condition would leave a residual reciprocal
square root undefined at `x = 1`, where the original integrand is zero. -/
private theorem square_quartic_original_residual_undefined_at_double_root :
    let r := rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion
    let env := Function.update squareQuarticSample "x" 1
    DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body ∧
      ¬ DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.integrals.head!.2 := by
  simp only [rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion, List.head!_cons]
  read_rule
  norm_num [squareQuarticSample, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

end OSR.Rubi
