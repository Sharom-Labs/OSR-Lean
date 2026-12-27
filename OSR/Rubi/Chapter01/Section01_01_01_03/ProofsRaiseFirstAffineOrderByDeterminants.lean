module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules025To056WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Raise the first order of three affine powers with only the determinant denominators -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Keep only the nonzero factors in the recurrence denominator. -/
def rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions : CalculusRule :=
  { rubi01_01_01_03Rule033ThreeLinearPowersReduction with
    id := "integration.rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:33"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

theorem rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions.conditions
      rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions.body
        rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions.result
      rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions, rubi01_01_01_03Rule033ThreeLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hg1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : b * e + -(a * f) = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2 hz3
  grind

theorem rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_real : rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

example :
    let env : String → ℝ := fun k =>
      if k ∈ ["n", "p", "x"] then 0 else if k = "m" then 1/3 else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions.body := by
  norm_num [rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions, rubi01_01_01_03Rule033ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Toolkit.productOfThreeLinearPowers, Toolkit.linearExpression, Toolkit.productOfLinearPowersNAndP]

theorem rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_off_all_cuts : rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions.HoldsOffAllCuts .complex :=
  rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_complex : rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_off_all_cuts

example :
    let env : String → ℂ := fun k =>
      if k ∈ ["n", "p", "x"] then 0 else if k = "m" then 1/3 else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions.body := by
  norm_num [rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions, rubi01_01_01_03Rule033ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Toolkit.productOfThreeLinearPowers, Toolkit.linearExpression, Toolkit.productOfLinearPowersNAndP]

/-- Keep only the nonzero factors in the recurrence denominator. -/
def rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionWithDeterminantConditions : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReduction with
    id := "integration.rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionWithDeterminantConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:30"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionWithDeterminantConditions_holds_real : rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionWithDeterminantConditions.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_real

example :
    let env : String → ℝ := fun k =>
      if k ∈ ["n", "p", "x"] then 0 else if k = "m" then 1/3 else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionWithDeterminantConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionWithDeterminantConditions.body := by
  norm_num [rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionWithDeterminantConditions, rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Toolkit.productOfThreeLinearPowers, Toolkit.linearExpression, Toolkit.productOfLinearPowersNAndP]

theorem rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionWithDeterminantConditions_holds_complex : rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionWithDeterminantConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_off_all_cuts

example :
    let env : String → ℂ := fun k =>
      if k ∈ ["n", "p", "x"] then 0 else if k = "m" then 1/3 else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionWithDeterminantConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionWithDeterminantConditions.body := by
  norm_num [rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionWithDeterminantConditions, rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Toolkit.productOfThreeLinearPowers, Toolkit.linearExpression, Toolkit.productOfLinearPowersNAndP]

/-- Keep only the nonzero factors in the recurrence denominator. -/
def rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionWithDeterminantConditions : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction with
    id := "integration.rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionWithDeterminantConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:31"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionWithDeterminantConditions_holds_real : rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionWithDeterminantConditions.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_real

example :
    let env : String → ℝ := fun k =>
      if k ∈ ["n", "p", "x"] then 0 else if k = "m" then 1/3 else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionWithDeterminantConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionWithDeterminantConditions.body := by
  norm_num [rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionWithDeterminantConditions, rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Toolkit.productOfThreeLinearPowers, Toolkit.linearExpression, Toolkit.productOfLinearPowersNAndP]

theorem rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionWithDeterminantConditions_holds_complex : rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionWithDeterminantConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule033ThreeLinearPowersReductionWithDeterminantConditions_holds_off_all_cuts

example :
    let env : String → ℂ := fun k =>
      if k ∈ ["n", "p", "x"] then 0 else if k = "m" then 1/3 else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionWithDeterminantConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionWithDeterminantConditions.body := by
  norm_num [rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReductionWithDeterminantConditions, rubi01_01_01_03Version4_16Rule031ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Toolkit.productOfThreeLinearPowers, Toolkit.linearExpression, Toolkit.productOfLinearPowersNAndP]

end OSR.Rubi
