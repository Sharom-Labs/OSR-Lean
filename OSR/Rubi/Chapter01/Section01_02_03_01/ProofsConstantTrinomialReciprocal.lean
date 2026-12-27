module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_03_01.StatedRule007
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.Toolkit

@[expose] public noncomputable section

/-! # A reciprocal of a constant trinomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The two terms are independently constant, or have the same power and cancel. -/
def constantTrinomialCriterion : List Condition :=
  let hn := Condition.eq (.var "n") (.var "n2")
  let ha := Condition.eq (.app2 .add (.var "b") (.var "c")) (.int 0)
  let hb := Condition.eq (.app2 .mul (.var "b") (.var "n")) (.int 0)
  let hc := Condition.eq (.app2 .mul (.var "c") (.var "n2")) (.int 0)
  [.or hb hn, .or hb ha, .or hc hn, .or hc ha]

def rubi01_02_03_01Rule007OneOverTrinomialExpansionConstantTrinomial : CalculusRule :=
  { rubi01_02_03_01Rule007OneOverTrinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_03_01Rule007OneOverTrinomialExpansionConstantTrinomial"
    shape := .antideriv
    conditions := constantTrinomialCriterion
    result := .app2 .mul (.var "x") rubi01_02_03_01Rule007OneOverTrinomialExpansionAnyCoefficients.body
    integrals := []
    description := "Integrate the reciprocal of a constant trinomial without a discriminant" }

private theorem scaled_power_constant {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {b n : 𝕜} (h : b * n = 0) (u v : 𝕜) : b * P.pow u n = b * P.pow v n := by
  rcases mul_eq_zero.mp h with rfl | rfl
  · simp
  · have hp (x : 𝕜) : P.pow x 0 = 1 := by simpa using K.pow_int x 0
    rw [hp, hp]

private theorem constant_trinomial_reciprocal {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    let r := rubi01_02_03_01Rule007OneOverTrinomialExpansionConstantTrinomial
    AntiderivativeHoldsForAllExponents I P "x" r.conditions r.body r.result := by
  dsimp only
  intro env hc t hF
  simp [rubi01_02_03_01Rule007OneOverTrinomialExpansionConstantTrinomial, constantTrinomialCriterion,
    rubi01_02_03_01Rule007OneOverTrinomialExpansionAnyCoefficients, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, K.pow_neg_one, -mul_eq_zero] at hc hF ⊢
  have hCase : (env "b" * env "n" = 0 ∧ env "c" * env "n2" = 0) ∨
      (env "n" = env "n2" ∧ env "b" + env "c" = 0) := by tauto
  let Q := fun v : 𝕜 => env "a" + env "b" * P.pow v (env "n") + env "c" * P.pow v (env "n2")
  have hQ (v : 𝕜) : Q v = Q t := by
    rcases hCase with ⟨hb, hc⟩ | ⟨hn, hc⟩
    · dsimp [Q]
      rw [scaled_power_constant K hb v t, scaled_power_constant K hc v t]
    · dsimp [Q]
      rw [← hn]
      conv_lhs => rw [add_assoc, ← add_mul, hc, zero_mul, add_zero]
      rw [add_assoc, ← add_mul, hc, zero_mul, add_zero]
  refine ⟨hF, ((hasDerivAt_id' t).mul_const (Q t)⁻¹).congr_of_eventuallyEq ?_ |>.congr_deriv (by simp [Q])⟩
  exact .of_forall fun v => by change v * (Q v)⁻¹ = v * (Q t)⁻¹; rw [hQ]

theorem rubi01_02_03_01Rule007OneOverTrinomialExpansionConstantTrinomial_holds_real :
    rubi01_02_03_01Rule007OneOverTrinomialExpansionConstantTrinomial.HoldsForAllExponents .real :=
  constant_trinomial_reciprocal PowerDerivativeLaws.real

theorem rubi01_02_03_01Rule007OneOverTrinomialExpansionConstantTrinomial_holds_complex :
    rubi01_02_03_01Rule007OneOverTrinomialExpansionConstantTrinomial.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  constant_trinomial_reciprocal PowerDerivativeLaws.complex

def constantTrinomialSample (k : String) : ℂ := if k = "n" ∨ k = "n2" then 0 else 1

theorem rubi01_02_03_01Rule007OneOverTrinomialExpansionConstantTrinomial_instance :
    let r := rubi01_02_03_01Rule007OneOverTrinomialExpansionConstantTrinomial
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex constantTrinomialSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex constantTrinomialSample r.body := by
  norm_num [rubi01_02_03_01Rule007OneOverTrinomialExpansionConstantTrinomial, constantTrinomialCriterion,
    rubi01_02_03_01Rule007OneOverTrinomialExpansionAnyCoefficients, constantTrinomialSample,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Expr.closed, Complex.cpow_zero]

end OSR.Rubi
