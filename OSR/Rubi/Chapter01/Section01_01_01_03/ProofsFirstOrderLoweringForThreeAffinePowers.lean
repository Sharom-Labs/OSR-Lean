module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules025To056WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules022To029OfThreeLinearPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Lower the first order of three affine powers by two -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Only the two slopes and the combined-order denominator need be nonzero. -/
def rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_03Rule030ThreeLinearPowersReduction with
    id := "integration.rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:30"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0),
    .ne (.var "d") (.int 0), .ne (.var "f") (.int 0)] }

theorem rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions.conditions
      rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions.body
        rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions.result
      rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions, rubi01_01_01_03Rule030ThreeLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd4.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a + b * t) (m + (-2)) = P.pow (a + b * t) m / (a + b * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + (-2)) = W2 at *
  generalize P.pow (c + d * t) (n + 1) = W3 at *
  generalize P.pow (e + f * t) (p + 1) = W4 at *
  generalize P.pow (a + b * t) m = W5 at *
  generalize P.pow (c + d * t) n = W6 at *
  generalize P.pow (e + f * t) p = W7 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : m + n + p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions_holds_real : rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

example :
    let env : String → ℝ := fun k => if k ∈ ["b", "n", "p", "x"] then 0 else if k = "m" then 1/3 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions, rubi01_01_01_03Rule030ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions_holds_off_all_cuts : rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions.HoldsOffAllCuts .complex :=
  rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions_holds_complex : rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions_holds_off_all_cuts

example :
    let env : String → ℂ := fun k => if k ∈ ["b", "n", "p", "x"] then 0 else if k = "m" then 1/3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions, rubi01_01_01_03Rule030ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Only the two slopes and the combined-order denominator need be nonzero. -/
def rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction with
    id := "integration.rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:27"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0),
    .ne (.var "d") (.int 0), .ne (.var "f") (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionWithDenominatorConditions_holds_real : rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions_holds_real

example :
    let env : String → ℝ := fun k => if k ∈ ["b", "n", "p", "x"] then 0 else if k = "m" then 1/3 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionWithDenominatorConditions, rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionWithDenominatorConditions_holds_complex : rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions_holds_off_all_cuts

example :
    let env : String → ℂ := fun k => if k ∈ ["b", "n", "p", "x"] then 0 else if k = "m" then 1/3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionWithDenominatorConditions, rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Only the two slopes and the combined-order denominator need be nonzero. -/
def rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReduction with
    id := "integration.rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:29"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0),
    .ne (.var "d") (.int 0), .ne (.var "f") (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionWithDenominatorConditions_holds_real : rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions_holds_real

example :
    let env : String → ℝ := fun k => if k ∈ ["b", "n", "p", "x"] then 0 else if k = "m" then 1/3 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionWithDenominatorConditions, rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionWithDenominatorConditions_holds_complex : rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule030ThreeLinearPowersReductionWithDenominatorConditions_holds_off_all_cuts

example :
    let env : String → ℂ := fun k => if k ∈ ["b", "n", "p", "x"] then 0 else if k = "m" then 1/3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionWithDenominatorConditions, rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
