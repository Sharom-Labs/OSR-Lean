module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules001To037
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_10.Lemmas.PowersPlusOneAndTwo
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "n")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "n") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)]
  priority := 12647
  description := "RUBI 4.1.10 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:16" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#16"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
open Lean.Parser.Tactic
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
local macro "trigGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) | grind -ring (ematch := 0))

set_option maxHeartbeats 1300000 in
theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.conditions rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.body rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.result rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.real _ (leftSummandOrSelf (leftSummandOrSelf rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.result))
    ((rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.integrals[0]!).2) ((rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.integrals[1]!).2)
    (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.result)) (leftFactorOfRightSummandOrOne rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hx := hF.self_of_nhds
    simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hx
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | kn
  · have hx := hF.self_of_nhds
    simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hx
  have en := (intValue?_eq_some_iff _ _).1 hn
  have hc0 := hcs _ List.mem_cons_self
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc0
  have hc1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc1
  have hc2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  trigSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at hc2
  have h0 := hF.self_of_nhds
  trigSimp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, derivativeExpr, IsDifferentiable, DerivativeLaws.real, FieldInterpretation.real, Expr.varList, em, en] at h0
  repeat' casesm* _ ∧ _
  have hnpos : 1 < kn := by exact_mod_cast hc0
  have hmB : 1 < km := by exact_mod_cast hc1
  clear hcs hF
  have hnne : (kn:ℝ)≠0 := by linarith only [hc0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals trigSimp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, derivativeExpr, IsDifferentiable, DerivativeLaws.real, FieldInterpretation.real, Expr.varList, em, en]
  case refine_9 =>
    obtain ⟨sw1, sw2⟩ := Section04_01_10.real_zpow_add_one_and_add_two (env "b" * Real.sin (env "e"+env "f"*t)) (kn-2) (by omega)
    have w1 : (env "b" * Real.sin (env "e"+env "f"*t))^(kn-1)=(env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)*(env "b" * Real.sin (env "e"+env "f"*t)) := by convert sw1 using 2; omega
    have w2 : (env "b" * Real.sin (env "e"+env "f"*t))^kn=(env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)*(env "b" * Real.sin (env "e"+env "f"*t))^2 := by convert sw2 using 2; omega
    obtain ⟨sl1, sl2⟩ := Section04_01_10.real_zpow_add_one_and_add_two (env "c" + env "d"*t) (km-2) (by omega)
    have l1 : (env "c" + env "d"*t)^(km-1)=(env "c" + env "d"*t)^(km-2)*(env "c" + env "d"*t) := by convert sl1 using 2; omega
    have l2 : (env "c" + env "d"*t)^km=(env "c" + env "d"*t)^(km-2)*(env "c" + env "d"*t)^2 := by convert sl2 using 2; omega
    simp only [w1,w2,l1,l2, show kn + -2=kn-2 by omega, show km + -2=km-2 by omega]
    generalize (env "b" * Real.sin (env "e"+env "f"*t))^(kn-2)=P
    generalize (env "c" + env "d"*t)^(km-2)=Q
    have circ := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
    generalize Real.sin (env "e"+env "f"*t)=S at circ ⊢
    generalize Real.cos (env "e"+env "f"*t)=T at circ ⊢
    have hT : T^2=1-S^2 := by linarith only [circ]
    field_simp [*]
    ring_nf
    rw [hT]
    ring
  all_goals (repeat' apply And.intro) <;> trigGuard

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.10 #16: splitting into two integrals. -/
theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.conditions
      rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.body rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.result
      rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hl2, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.1 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-2)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hb2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v)
    hb1.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + (-1)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + (-2)) = P.pow (b * I.sin (e + f * t)) n /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  have hp3 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp4 : P.pow (c + d * t) (m + (-2)) = P.pow (c + d * t) m / (c + d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 hp1 hp2 hp3 hp4
  generalize P.pow (b * I.sin (e + f * t)) (n + (-1)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + (-2)) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  generalize P.pow (c + d * t) (m + (-1)) = W4 at *
  generalize P.pow (c + d * t) (m + (-2)) = W5 at *
  generalize P.pow (c + d * t) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb2_b : b ≠ 0 := by
    rintro rfl
    simp at hb20
  have hb2_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb20
  field_simp
  subst hz1
  grind

theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_real : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_complex : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy_holds_complex : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy, rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy_holds_real : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy, rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy_holds_real_integer_exponents : rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0))]
    (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy, rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule016LinearPowerTimesSinPowerReductionListCopyNondegenerate_holds_real_integer_exponents
