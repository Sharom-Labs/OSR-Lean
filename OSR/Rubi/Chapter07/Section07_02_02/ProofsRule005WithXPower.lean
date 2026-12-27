module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_02.StatedRules001To007
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolic
import OSR.Toolkit.InverseHyperbolicCosine
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "m") (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .gt (.int (-2)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 11962
  description := "RUBI 7.2.2 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n:5" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.2 (d x)^m (a+b arccosh(c x))^n.m#5"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

set_option maxHeartbeats 800000 in
theorem rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real_integer_exponents : rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.Holds .real := by
  apply two_integral_reduction_holds_real_of_hasDerivAt rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.body (leftSummandOrSelf (leftSummandOrSelf rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.result))
    (rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.integrals[0]!).2 (rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.integrals[1]!).2
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.result)
    (by decide) (by decide) (by decide)
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _|m
  · have H := hF.self_of_nhds
    ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at H
  rcases hn : intValue? (env "n") with _|n
  · have H := hF.self_of_nhds
    ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g1 := hcs _ (show rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.conditions[1]! ∈ _ by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate])
  have g2 := hcs _ (show rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.conditions[2]! ∈ _ by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate])
  have g3 := hcs _ (show rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.conditions[3]! ∈ _ by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate])
  ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g1 g2 g3
  have mpos : 0 < m := by exact_mod_cast g1
  have nneg : n < -2 := by exact_mod_cast g2
  have ct := Toolkit.one_lt_mul_of_eventually_one_le (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en] at hw
    tauto)
  have nearCT : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    (continuousAt_const.mul continuousAt_id).tendsto.eventually (lt_mem_nhds ct)
  have ppos : 0 < 1+env "c"*t := by linarith
  have npos : 0 < -1+env "c"*t := by linarith
  have p0 := (Real.sqrt_pos.2 ppos).ne'
  have n0 := (Real.sqrt_pos.2 npos).ne'
  have psq := Real.sq_sqrt ppos.le
  have nsq := Real.sq_sqrt npos.le
  have dA := hasDerivAt_const_add_mul_arcosh (a:=env "a") (b:=env "b") ct
  have v0 : env "a"+env "b"*Real.arcosh (env "c"*t) ≠ 0 := by
    have hh := hF.self_of_nhds
    ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en] at hh
    have z : n<0 := by omega
    tauto
  repeat' casesm* _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, em, en]
    tauto
  · ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, leftFactorOfRightSummandOrOne, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, em, en]
    tauto
  · filter_upwards [hF,nearCT] with w hw hct
    ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, em, en] at hw ⊢
    have hp : 0 < 1+env "c"*w := by linarith only [hct]
    have hn' : 0 < -1+env "c"*w := by linarith only [hct]
    have hpr := (Real.sqrt_pos.2 hp).ne'
    have hnr := (Real.sqrt_pos.2 hn').ne'
    have nz : n<0 := by omega
    have vw : env "a"+env "b"*Real.arcosh (env "c"*w) ≠ 0 := by tauto
    grind only
  · ruleSimp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, FieldInterpretation.real, em, en]
    have dx := (hasDerivAt_zpow m t (Or.inr mpos.le))
    have dl := (hasDerivAt_id' t).const_mul (env "c")
    have dp := (dl.const_add 1).sqrt ppos.ne'
    have dn := (dl.const_add (-1)).sqrt npos.ne'
    have dv := (hasDerivAt_zpow (n+1) _ (Or.inl v0)).comp t dA
    apply ((((dx.mul dp).mul dn).mul dv).mul_const _).congr_deriv
    ruleSimp [Pi.mul_apply, Function.comp_apply, Int.cast_add, Int.cast_one, add_sub_cancel_right]
    rw [real_zpow_add_one_of_neg_imp_ne_zero (x:=t) (m:=m) (by omega),
      zpow_eq_zpow_pred_mul_self (x:=t) (k:=m) (by omega),
      real_zpow_add_one_of_neg_imp_ne_zero (x:=env "a"+env "b"*Real.arcosh (env "c"*t)) (m:=n) (fun _ => v0)]
    generalize t^(m-1)=M
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))^n=N
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))=A
    generalize Real.sqrt (1+env "c"*t)=P at p0 psq ⊢
    generalize Real.sqrt (-1+env "c"*t)=Q at n0 nsq ⊢
    field_simp [*]
    ring_nf
    simp only [psq,nsq]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.2.2 #5: splitting into two integrals. -/
theorem rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.conditions
      rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.body rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.result
      rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord2.1 _ hl1
  have hbbn := chc.eventually_sqrt_factors_defined_ne_zero ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3, hbbr5, hbbs5] with x hba hbb hbc hbbr3 hbbs3 hbbr5
      hbbs5
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => 1 + c * v) (ic.root _ hbbr5.self_of_nhds hbbs5u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => -1 + c * v) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n * (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow t (m + (-1)) = W3 at *
  generalize P.pow t (m + 1) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real : rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate.HoldsForAllExponents .real :=
  rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction_holds_real : rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction, rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "n")) (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction_holds_real_integer_exponents : rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction, rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-2)) (.var "n")) (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_02Rule005XPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real_integer_exponents
