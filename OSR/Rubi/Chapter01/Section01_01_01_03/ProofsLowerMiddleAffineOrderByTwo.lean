module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules025To056WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Lower the middle order by two without order selectors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Keep only the hypotheses used by the recurrence and its denominators. -/
def rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions : CalculusRule :=
  { rubi01_01_01_03Rule028ThreeLinearPowersReduction with
    id := "integration.rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:28"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

theorem rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions.conditions
      rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions.body
        rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions.result
      rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions, rubi01_01_01_03Rule028ThreeLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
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
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd4.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t) (n + (-2)) = P.pow (c + d * t) n / (c + d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp3 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + (-2)) = W2 at *
  generalize P.pow (a + b * t) (m + 1) = W3 at *
  generalize P.pow (e + f * t) (p + 1) = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (a + b * t) m = W6 at *
  generalize P.pow (e + f * t) p = W7 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : b * e + -(a * f) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

theorem rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions_holds_real : rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

example :
    let env : String → ℝ := fun k =>
      if k = "c" then 2 else if k = "e" then 3 else if k ∈ ["a", "b", "d", "f"] then 1 else if k = "m" then 1/3 else 0
    AllConditionsHold .real .real env rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions.conditions ∧ TermIsDefined .real .real env rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions, rubi01_01_01_03Rule028ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions_holds_complex : rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

example :
    let env : String → ℂ := fun k =>
      if k = "c" then 2 else if k = "e" then 3 else if k ∈ ["a", "b", "d", "f"] then 1 else if k = "m" then 1/3 else 0
    AllConditionsHold .complex .complex env rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions.conditions ∧ TermIsDefined .complex .complex env rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions.body := by
  norm_num [rubi01_01_01_03Rule028ThreeLinearPowersReductionWithDenominatorConditions, rubi01_01_01_03Rule028ThreeLinearPowersReduction, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
