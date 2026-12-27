module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_06.StatedRules001To024
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter06.Section06_07_06.Lemmas.DerivativeValues
import OSR.Toolkit.Hyperbolic
import OSR.Toolkit.MiscellaneousHyperbolic
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .coth (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9821
  description := "RUBI 6.7.6 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p:21" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.6 (c+d x)^m hyper(a+b x)^n hyper(a+b x)^p.m#21"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]) | skip)
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1000000 in
theorem rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_real_integer_exponents : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.Holds .real := by
  refine reduction_holds_real_of_direct_hasDerivAt _ (leftSummandOrSelfOfSum rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.result) (rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm] at hz
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have hz := hF.self_of_nhds
    trigSimp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hn] at hz
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have im1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have i2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have hm1 : FieldInterpretation.real.toInt? (env "m"+(-1)) = some (m+(-1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hn1 : FieldInterpretation.real.toInt? (env "n"+(1)) = some (n+(1)) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have g1 := hc (.gt (.var "m") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g1
  have g3 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at g3
  have hmPos : 0 < m := by
    change 0 < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have denominator : (((env "b" * env "d") * (env "n" + (1)))) ≠ 0 := by trigSimp [mul_eq_zero] at g3 ⊢; tauto
  have denFactors := denominator
  simp only [ne_eq, mul_eq_zero, not_or] at denFactors
  repeat' casesm* _ ∧ _
  have domains (v : ℝ) (hv : Defined FieldInterpretation.real (Function.update env "x" v) rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.body) :
      (n < 0 → (env "a"+env "b"*(FieldInterpretation.real.fn .csch (env "c"+env "d"*v))) ≠ 0) ∧ Real.sinh (env "c"+env "d"*v) ≠ 0 := by
    change (n < 0 → (env "a"+env "b"*(FieldInterpretation.real.fn .csch (env "c"+env "d"*v))) ≠ 0) ∧ FieldInterpretation.real.fnDefined .csch (env "c"+env "d"*v)
    trigSimp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1] at hv
    tauto
  have tanhDef (z : ℝ) : FieldInterpretation.real.fnDefined .tanh z := trivial
  have sechDef (z : ℝ) : FieldInterpretation.real.fnDefined .sech z := trivial
  have sinhDef (z : ℝ) : FieldInterpretation.real.fnDefined .sinh z := trivial
  have coshDef (z : ℝ) : FieldInterpretation.real.fnDefined .cosh z := trivial
  have cschDef (z : ℝ) : FieldInterpretation.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := Iff.rfl
  have cothDef (z : ℝ) : FieldInterpretation.real.fnDefined .coth z ↔ Real.sinh z ≠ 0 := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · filter_upwards [hF] with v hv
    have h := domains v hv
    rcases h with ⟨h, pole⟩
    have argNonzero : env "c"+env "d"*v ≠ 0 := by intro hh; rw [hh,Real.sinh_zero] at pole; exact pole rfl
    have hneg : (n+1) < 0 → (env "a"+env "b"*(FieldInterpretation.real.fn .csch (env "c"+env "d"*v))) ≠ 0 := by intro hlt; apply h; omega
    trigObligation (trigSimp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef])
  · have ht := domains t hF.self_of_nhds
    rcases ht with ⟨ht, pole⟩
    have valid : (env "a"+env "b"*(FieldInterpretation.real.fn .csch (env "c"+env "d"*t))) ≠ 0 ∨ 0 ≤ (n+1) := by
      by_cases hk : (n+1)<0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have du := hasDerivAt_real_zpow_comp (Toolkit.hasDerivAt_real_linear (env "e") (env "f") t) m (Or.inr (le_of_lt hmPos))
    have df := (hasDerivAt_real_csch pole).comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)
    have dv := hasDerivAt_real_zpow_comp ((df.const_mul (env "b")).const_add (env "a")) (n+1) valid
    have dp := ((du.const_mul (-1:ℝ)).mul dv).mul_const (((env "b" * env "d") * (env "n" + (1))))⁻¹
    refine ⟨Section06_07_06.derivativeValueOfHasDerivAt dp, ?_, ?_⟩
    · trigSimp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.derivativeValueOfHasDerivAt] at dp ⊢
      exact dp
    · trigSimp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, Defined, eval, hm, hn, im1, i1, i2, hm1, hn1, tanhDef, sechDef, sinhDef, coshDef, cschDef, cothDef, Function.comp_def, Section06_07_06.derivativeValueOfHasDerivAt]
      simp only [← em, ← en]
      field_simp [denominator]
      ring_nf

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.7.6 #21: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.conditions
      rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.body rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.result
      rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csch_ne _ hb2.self_of_nhds
  have hb30 := fc.coth_ne _ hb3.self_of_nhds
  have hb40 := fc.csch_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csch (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csch (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_csch fc hb20)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csch (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.csch (c + d * t)) n * (a + b * I.fn UnaryOperation.csch (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.coth_eq, fc.csch_eq] at *
  generalize P.pow (a + b * (I.fn UnaryOperation.sinh (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.fn UnaryOperation.sinh (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  have hsc3 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e + f * t) m = W4 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * sh1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_real : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_off_all_cuts : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_complex : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction_holds_complex : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction, rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction_holds_real : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction, rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction_holds_real_integer_exponents : rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction, rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_holds_real_integer_exponents
