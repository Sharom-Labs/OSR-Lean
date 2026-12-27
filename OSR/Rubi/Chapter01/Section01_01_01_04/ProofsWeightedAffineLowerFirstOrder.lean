module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules008To024WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Lower the first order in a linearly weighted product -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep only the nonzero factors of the denominator. -/
def rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction with
    id := "integration.rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:12"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
      .ne (.var "d") (.int 0), .ne (.var "f") (.int 0)] }

/-- Keep only the nonzero factors of the denominator. -/
def rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction with
    id := "integration.rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:12"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
      .ne (.var "d") (.int 0), .ne (.var "f") (.int 0)] }

/-- Keep only the nonzero factors of the denominator. -/
def rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReduction with
    id := "integration.rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionWithDenominatorConditions"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:13"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
      .ne (.var "d") (.int 0), .ne (.var "f") (.int 0)] }

theorem rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions
      rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body
        rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.result
      rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : m + n + p + 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_real :
    rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_complex :
    rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "x" then 0 else if k = "m" then -1/3 else if k = "n" then 1/4
      else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReductionWithDenominatorConditions, rubi01_01_01_04Version4_16Rule013ThreeLinearPowersTimesLinearReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
