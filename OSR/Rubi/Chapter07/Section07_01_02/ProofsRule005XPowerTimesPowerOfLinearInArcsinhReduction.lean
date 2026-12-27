module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_02.StatedRules001To007
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolic
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.RealDerivatives
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem Section07_01_02.hasDerivAt_linear_in_arsinh (a b c t : ℝ) :
    HasDerivAt (fun w : ℝ => a + b * Real.arsinh (c * w))
      (b * c * (Real.sqrt (1 + c^2 * t^2))⁻¹) t := by
  have dl : HasDerivAt (fun w : ℝ => c * w) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  refine ((((RealDerivatives.hasStrictDerivAt_arsinh _).hasDerivAt.comp t dl).const_mul b).const_add a).congr_deriv ?_
  ring_nf

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .gt (.int (-2)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9924
  description := "RUBI 7.1.2 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n:5" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.2 (d x)^m (a+b arcsinh(c x))^n.m#5"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

set_option maxHeartbeats 800000 in
theorem rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_real_integer_exponents : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.Holds .real := by
  apply two_integral_reduction_holds_real_of_hasDerivAt rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.body (leftSummandOrSelf (leftSummandOrSelf rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.result))
    (rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.integrals[0]!).2 (rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.integrals[1]!).2
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.result)
    (by decide) (by decide) (by decide)
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have H := hF.self_of_nhds
    ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := hF.self_of_nhds
    ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g1 := hcs _ (show rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.conditions[1]! ∈ _ by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate])
  have g2 := hcs _ (show rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.conditions[2]! ∈ _ by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate])
  have g3 := hcs _ (show rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.conditions[3]! ∈ _ by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate])
  ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g1 g2 g3
  have mpos : 0 < m := by exact_mod_cast g1
  have nneg : n < -2 := by exact_mod_cast g2
  have rootPos (w : ℝ) : 0 < 1 + (env "c")^2 * w^2 := by positivity
  have root0 := (Real.sqrt_pos.2 (rootPos t)).ne'
  have rootSq := Real.sq_sqrt (rootPos t).le
  have dA := Section07_01_02.hasDerivAt_linear_in_arsinh (env "a") (env "b") (env "c") t
  have v0 : env "a" + env "b" * Real.arsinh (env "c" * t) ≠ 0 := by
    have H := hF.self_of_nhds
    ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en] at H
    have hn0 : n < 0 := by omega
    tauto
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, em, en]
    tauto
  · ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, em, en]
    tauto
  · filter_upwards [hF] with w hw
    ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, em, en] at hw ⊢
    have hr := (Real.sqrt_pos.2 (rootPos w)).ne'
    have hn0 : n < 0 := by omega
    have vw : env "a" + env "b" * Real.arsinh (env "c" * w) ≠ 0 := by tauto
    grind only
  · ruleSimp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, FieldInterpretation.real, em, en]
    have dx := hasDerivAt_zpow m t (Or.inr mpos.le)
    have dq : HasDerivAt (fun w : ℝ => 1 + (env "c")^2 * w^2) (2 * (env "c")^2 * t) t := by
      apply ((((hasDerivAt_id t).pow 2).const_mul ((env "c")^2)).const_add 1).congr_deriv
      simp
      ring
    have ds := dq.sqrt (rootPos t).ne'
    have dv := (hasDerivAt_zpow (n + 1) _ (Or.inl v0)).comp t dA
    apply (((dx.mul ds).mul dv).mul_const _).congr_deriv
    ruleSimp [Pi.mul_apply, Function.comp_apply, Int.cast_add, Int.cast_one, add_sub_cancel_right]
    rw [real_zpow_add_one_of_neg_imp_ne_zero (x:=t) (m:=m) (by omega),
      zpow_eq_zpow_pred_mul_self (x:=t) (k:=m) (by omega),
      real_zpow_add_one_of_neg_imp_ne_zero (x:=env "a" + env "b" * Real.arsinh (env "c" * t)) (m:=n) (fun _ => v0)]
    generalize t^(m-1) = M
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t))^n = N
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) = A
    generalize Real.sqrt (1 + (env "c")^2 * t^2) = S at root0 rootSq ⊢
    field_simp [*]
    ring_nf
    simp only [rootSq]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.1.2 #5: splitting into two integrals. -/
theorem rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.conditions
      rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.body rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.result
      rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord2.1 _ hl1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n * (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow t (m + (-1)) = W3 at *
  generalize P.pow t (m + 1) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_real : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_off_all_cuts : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_complex : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction, rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "n")) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction_holds_real : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction, rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "n")) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction_holds_real_integer_exponents : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction, rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "n")) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate_holds_real_integer_exponents
