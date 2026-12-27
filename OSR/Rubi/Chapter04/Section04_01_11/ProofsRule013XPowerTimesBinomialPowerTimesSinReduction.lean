module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_11.StatedRules001To022
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18340
  description := "RUBI 4.1.11 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:13" "4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin.m#13"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have idx0 : intValue? ((((p:ℝ) + 1) + -1) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx7 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx8 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  have guard1 := hcs (rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard1
  have bound1 : p < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard2
  have guard4 := hcs (rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.conditions[4]!) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard4
  have hmrel : m = n + -1 := by exact_mod_cast guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13]
  all_goals try solve | grind -ring (splits := 5)
  simp only [mul_zpow, hmrel] 
  field_simp [*]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.11 #13: raising `p` by 1. -/
theorem rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.conditions
      rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.body rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.result
      rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, hl1, he1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, n + (-1) = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t (n + (-1)) hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow t (n + (-1)) = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_real : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_complex : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy_holds_complex : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy, rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy_holds_real : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy, rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy_holds_real_integer_exponents : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy, rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_real_integer_exponents
