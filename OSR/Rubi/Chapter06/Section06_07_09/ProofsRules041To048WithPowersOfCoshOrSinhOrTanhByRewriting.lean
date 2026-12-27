module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules029To050WithProductsOfHyperbolicFunctions
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

theorem Section06_07_09.rewriting_holds_of_pointwise_eq {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜)
    {F H : Expr} {cs : List Condition}
    (pointwise : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ w,
      Defined I (Function.update env "x" w) F →
      Defined I (Function.update env "x" w) H ∧
        eval I (Function.update env "x" w) F = eval I (Function.update env "x" w) H) :
    ReductionHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env guards t source
  refine ⟨?_, fun Φ slopes => ?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact source.mono fun w hw => (pointwise env guards w hw).1
  · refine ⟨Eventually.of_forall fun _ => trivial, ?_⟩
    rw [(pointwise env guards t source.self_of_nhds).2]
    simpa [eval, assignmentWithIntegralValues] using slopes ("I1", H) (by simp)

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem Section06_07_09.tanh_eq_one_sub_two_div_one_add_exp (v : ℂ) (h : Complex.cosh v ≠ 0) :
    1 + Complex.exp (2*v) ≠ 0 ∧ Complex.tanh v = 1 - 2*(1 + Complex.exp (2*v))⁻¹ := by
  have eq : 1 + Complex.exp (2*v) = 2*Complex.exp v*Complex.cosh v := by
    rw [Complex.cosh, Complex.exp_neg, two_mul v, Complex.exp_add]
    field_simp [Complex.exp_ne_zero]
    ring
  have denom : 1 + Complex.exp (2*v) ≠ 0 := by rw [eq]; exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) h
  refine ⟨denom, ?_⟩
  rw [Complex.tanh_eq_sinh_div_cosh, eq]
  field_simp [Complex.exp_ne_zero,h]
  rw [Complex.sinh, Complex.cosh, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]
  ring

theorem rubi06_07_09Rule045SinhTimesTanhRewriting_holds_complex_integer_exponents : rubi06_07_09Rule045SinhTimesTanhRewriting.Holds .complex := by
  apply Section06_07_09.rewriting_holds_of_pointwise_eq FieldInterpretation.complex
  intro env _ w hw
  have i1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  normalise [rubi06_07_09Rule045SinhTimesTanhRewriting, Defined, eval, FieldInterpretation.complex, i1] at hw ⊢
  obtain ⟨denom, eq⟩ := Section06_07_09.tanh_eq_one_sub_two_div_one_add_exp _ hw
  refine ⟨denom, ?_⟩
  rw [eq, Complex.sinh]
  simp only [neg_add_rev, sub_eq_add_neg]
  ring

theorem rubi06_07_09Rule048CoshTimesTanhRewriting_holds_complex_integer_exponents : rubi06_07_09Rule048CoshTimesTanhRewriting.Holds .complex := by
  apply Section06_07_09.rewriting_holds_of_pointwise_eq FieldInterpretation.complex
  intro env _ w hw
  have i1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  normalise [rubi06_07_09Rule048CoshTimesTanhRewriting, Defined, eval, FieldInterpretation.complex, i1] at hw ⊢
  obtain ⟨denom, eq⟩ := Section06_07_09.tanh_eq_one_sub_two_div_one_add_exp _ hw
  refine ⟨denom, ?_⟩
  rw [eq, Complex.cosh]
  simp only [neg_add_rev, sub_eq_add_neg]
  ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_09Rule045SinhTimesTanhRewriting_holds_real_integer_exponents : rubi06_07_09Rule045SinhTimesTanhRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule045SinhTimesTanhRewriting.conditions rubi06_07_09Rule045SinhTimesTanhRewriting.body rubi06_07_09Rule045SinhTimesTanhRewriting.result rubi06_07_09Rule045SinhTimesTanhRewriting.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi06_07_09Rule045SinhTimesTanhRewriting, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule045SinhTimesTanhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule045SinhTimesTanhRewriting, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity)
  · exact Eventually.of_forall fun w => by
      simp [rubi06_07_09Rule045SinhTimesTanhRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity)
  · simp only [rubi06_07_09Rule045SinhTimesTanhRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi06_07_09Rule045SinhTimesTanhRewriting, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (hΦ1.const_mul (1))
    convert hD using 1
    · funext v
      simp [rubi06_07_09Rule045SinhTimesTanhRewriting, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals ring1
    · simp [rubi06_07_09Rule045SinhTimesTanhRewriting, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

theorem rubi06_07_09Rule048CoshTimesTanhRewriting_holds_real_integer_exponents : rubi06_07_09Rule048CoshTimesTanhRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_09Rule048CoshTimesTanhRewriting.conditions rubi06_07_09Rule048CoshTimesTanhRewriting.body rubi06_07_09Rule048CoshTimesTanhRewriting.result rubi06_07_09Rule048CoshTimesTanhRewriting.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi06_07_09Rule048CoshTimesTanhRewriting, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_09Rule048CoshTimesTanhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi06_07_09Rule048CoshTimesTanhRewriting, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> first | tauto | (apply ne_of_gt; positivity)
  · exact Eventually.of_forall fun w => by
      simp [rubi06_07_09Rule048CoshTimesTanhRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> first | tauto | (apply ne_of_gt; positivity)
  · simp only [rubi06_07_09Rule048CoshTimesTanhRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    have hΦ1 := hΦ
    simp only [rubi06_07_09Rule048CoshTimesTanhRewriting, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1
    have hD := (hΦ1.const_mul (1))
    convert hD using 1
    · funext v
      simp [rubi06_07_09Rule048CoshTimesTanhRewriting, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals ring1
    · simp [rubi06_07_09Rule048CoshTimesTanhRewriting, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.sinh_eq, Real.cosh_eq, Real.tanh_eq_sinh_div_cosh, Real.exp_neg, mul_add, two_mul,
          Real.exp_add, neg_add]; field_simp; ring1)
      | ((try casesm* _ ∧ _); field_simp; grind)
      | ((try casesm* _ ∧ _); grind)
      | ((try casesm* _ ∧ _); field_simp; simp only [Real.sq_sqrt, Real.sqrt_mul_self, pow_two, *] <;> ring1)
      | ((try casesm* _ ∧ _); rw [div_eq_iff (by positivity)] <;> field_simp <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption)] <;> ring1)
      | ((try casesm* _ ∧ _); field_simp; rw [Real.sq_sqrt (by assumption), Real.sq_sqrt (by assumption)] <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_09Rule041TwoSinhPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule041TwoSinhPowersRewriting.conditions rubi06_07_09Rule041TwoSinhPowersRewriting.body rubi06_07_09Rule041TwoSinhPowersRewriting.result rubi06_07_09Rule041TwoSinhPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule041TwoSinhPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hF
  have e1 : -1 * I.exp (-1 * a + -1 * b * x) + I.exp (a + b * x) = 2 * I.fn .sinh (a + b * x) := by
    rw [show -1 * a + -1 * b * x = -(a + b * x) by ring, L.fn.exp_neg, L.fn.sinh_exp]
    ring
  have e2 : -1 * I.exp (-1 * c + -1 * d * x) + I.exp (c + d * x) = 2 * I.fn .sinh (c + d * x) := by
    rw [show -1 * c + -1 * d * x = -(c + d * x) by ring, L.fn.exp_neg, L.fn.sinh_exp]
    ring
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.scale_mul 2 _ q (.inr (L.lt_ofNat 2)) two_ne_zero h2
  obtain ⟨h5, -, h6⟩ := L.scale 2 _ q (.inr (L.lt_ofNat 2)) h4
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) h3) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) (r := P.pow 2 q * (2 : 𝕜) ^ k) 1 k h5 rfl
    (by push_cast; ring) (by rw [zpow_one])
  have h7 := L.pow_ne h5
  have h8 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [e1, e2, h6, p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h4, p1.1⟩, ⟨p3.1, mul_ne_zero h7 h8⟩, by field_simp⟩

theorem rubi06_07_09Rule041TwoSinhPowersRewriting_holds_real : rubi06_07_09Rule041TwoSinhPowersRewriting.HoldsForAllExponents .real := rubi06_07_09Rule041TwoSinhPowersRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi06_07_09Rule041TwoSinhPowersRewriting_holds_complex : rubi06_07_09Rule041TwoSinhPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule041TwoSinhPowersRewriting_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi06_07_09Rule042TwoCoshPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule042TwoCoshPowersRewriting.conditions rubi06_07_09Rule042TwoCoshPowersRewriting.body rubi06_07_09Rule042TwoCoshPowersRewriting.result rubi06_07_09Rule042TwoCoshPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule042TwoCoshPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hF
  have e1 : I.exp (-1 * a + -1 * b * x) + I.exp (a + b * x) = 2 * I.fn .cosh (a + b * x) := by
    rw [show -1 * a + -1 * b * x = -(a + b * x) by ring, L.fn.exp_neg, L.fn.cosh_exp]
    ring
  have e2 : I.exp (-1 * c + -1 * d * x) + I.exp (c + d * x) = 2 * I.fn .cosh (c + d * x) := by
    rw [show -1 * c + -1 * d * x = -(c + d * x) by ring, L.fn.exp_neg, L.fn.cosh_exp]
    ring
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.scale_mul 2 _ q (.inr (L.lt_ofNat 2)) two_ne_zero h2
  obtain ⟨h5, -, h6⟩ := L.scale 2 _ q (.inr (L.lt_ofNat 2)) h4
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) h3) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) (r := P.pow 2 q * (2 : 𝕜) ^ k) 1 k h5 rfl
    (by push_cast; ring) (by rw [zpow_one])
  have h7 := L.pow_ne h5
  have h8 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [e1, e2, h6, p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h4, p1.1⟩, ⟨p3.1, mul_ne_zero h7 h8⟩, by field_simp⟩

theorem rubi06_07_09Rule042TwoCoshPowersRewriting_holds_real : rubi06_07_09Rule042TwoCoshPowersRewriting.HoldsForAllExponents .real := rubi06_07_09Rule042TwoCoshPowersRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi06_07_09Rule042TwoCoshPowersRewriting_holds_complex : rubi06_07_09Rule042TwoCoshPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule042TwoCoshPowersRewriting_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting.conditions rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting.body rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting.result rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hF
  have e1 : -1 * I.exp (-1 * a + -1 * b * x) + I.exp (a + b * x) = 2 * I.fn .sinh (a + b * x) := by
    rw [show -1 * a + -1 * b * x = -(a + b * x) by ring, L.fn.exp_neg, L.fn.sinh_exp]
    ring
  have e2 : I.exp (-1 * c + -1 * d * x) + I.exp (c + d * x) = 2 * I.fn .cosh (c + d * x) := by
    rw [show -1 * c + -1 * d * x = -(c + d * x) by ring, L.fn.exp_neg, L.fn.cosh_exp]
    ring
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.scale_mul 2 _ q (.inr (L.lt_ofNat 2)) two_ne_zero h2
  obtain ⟨h5, -, h6⟩ := L.scale 2 _ q (.inr (L.lt_ofNat 2)) h4
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) h3) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) (r := P.pow 2 q * (2 : 𝕜) ^ k) 1 k h5 rfl
    (by push_cast; ring) (by rw [zpow_one])
  have h7 := L.pow_ne h5
  have h8 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [e1, e2, h6, p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h4, p1.1⟩, ⟨p3.1, mul_ne_zero h7 h8⟩, by field_simp⟩

theorem rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting_holds_real : rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting.HoldsForAllExponents .real := rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting_holds_complex : rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule043SinhPowerTimesCoshPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting.conditions rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting.body rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting.result rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hF
  have e1 : I.exp (-1 * a + -1 * b * x) + I.exp (a + b * x) = 2 * I.fn .cosh (a + b * x) := by
    rw [show -1 * a + -1 * b * x = -(a + b * x) by ring, L.fn.exp_neg, L.fn.cosh_exp]
    ring
  have e2 : -1 * I.exp (-1 * c + -1 * d * x) + I.exp (c + d * x) = 2 * I.fn .sinh (c + d * x) := by
    rw [show -1 * c + -1 * d * x = -(c + d * x) by ring, L.fn.exp_neg, L.fn.sinh_exp]
    ring
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.scale_mul 2 _ q (.inr (L.lt_ofNat 2)) two_ne_zero h2
  obtain ⟨h5, -, h6⟩ := L.scale 2 _ q (.inr (L.lt_ofNat 2)) h4
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero (two_ne_zero (α := 𝕜)) h3) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h3 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) (r := P.pow 2 q * (2 : 𝕜) ^ k) 1 k h5 rfl
    (by push_cast; ring) (by rw [zpow_one])
  have h7 := L.pow_ne h5
  have h8 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  rw [e1, e2, h6, p1.2, p2.2, p3.2, mul_zpow]
  exact ⟨⟨h4, p1.1⟩, ⟨p3.1, mul_ne_zero h7 h8⟩, by field_simp⟩

theorem rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting_holds_real : rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting.HoldsForAllExponents .real := rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting_holds_complex : rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule044CoshPowerTimesSinhPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
