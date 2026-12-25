module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules001To050
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03_07.RuleLemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule004ArccothOfBinomialOverXExpansion_holds_real_integer_exponents : rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.conditions rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.body rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.result rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.integrals
  intro env _ t source
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_07Rule004ArccothOfBinomialOverXExpansion,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with z h
    all_goals norm_num [rubi07_03_07Rule004ArccothOfBinomialOverXExpansion,Defined,eval,FieldInterpretation.real] at h ⊢
    all_goals (repeat' apply And.intro) <;> first | tauto | (have b := h; grind)
  · apply Eventually.of_forall
    intro w
    norm_num [rubi07_03_07Rule004ArccothOfBinomialOverXExpansion,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real]
  · have s₁ := slopes (rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.integrals[0]!) (by simp [rubi07_03_07Rule004ArccothOfBinomialOverXExpansion])
    have s₂ := slopes (rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.integrals[1]!) (by simp [rubi07_03_07Rule004ArccothOfBinomialOverXExpansion])
    have h := source.self_of_nhds
    norm_num [rubi07_03_07Rule004ArccothOfBinomialOverXExpansion,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real] at s₁ s₂ h ⊢
    apply ((s₁.const_mul (1/2:ℝ)).add (s₂.const_mul (1/2:ℝ)).neg).congr_deriv
    rw [Toolkit.artanh_eq_half_log_difference _ (by tauto) (by tauto)]
    ring

end

section
open OSR OSR.Calculus

/-- Source erratum candidate. 7.3.7 #22 needs the positive sign, as shown by
differentiating its primitive where the real ArcCoth projection is defined. -/
def rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign : CalculusRule := {rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm with
  id := rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.id ++ "CorrectedSign"
  result := match rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.result with
    | .app2 .mul (.app2 .mul (.int (-1)) u) v => .app2 .mul u v
    | z => z,
  conditions := [.eq (.var "b") (Toolkit.powerExpression (.var "c") (.int (2))), .ne (.var "m") (.int (-1))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign_holds_real_integer_exponents : rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.Holds .real := by
  change AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.conditions rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.body rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.result
  intro env guards t source
  have hb := guards _ (show rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions[0]! ∈ rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.conditions by simp [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign,rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
  norm_num [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,Condition.Holds,Defined,eval,FieldInterpretation.real] at hb
  have gm := guards _ (show rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions[1]! ∈ rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.conditions by simp [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign,rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
  norm_num [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,Condition.Holds,Defined,eval,FieldInterpretation.real] at gm
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign,rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,Defined,eval,FieldInterpretation.real,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have no : env "m"+1≠0 := by intro eq; apply gm; linarith
  have atPt := source.self_of_nhds
  norm_num [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign,rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm,m1] at atPt
  have pos : 0 < env "a"+env "b"*t^2 := by
    by_contra! h
    have := Real.sqrt_eq_zero_of_nonpos h
    grind
  have ct : env "c"*t ≠ 0 := by simp; tauto
  have lo : -1 < Toolkit.sqrtOverCTimesXValue (env "a") (env "b") (env "c") t := by
    simp [Toolkit.sqrtOverCTimesXValue,Toolkit.sqrtOfAPlusBTimesSquareValue,div_eq_mul_inv]
    tauto
  have hi : Toolkit.sqrtOverCTimesXValue (env "a") (env "b") (env "c") t <1 := by
    simp [Toolkit.sqrtOverCTimesXValue,Toolkit.sqrtOfAPlusBTimesSquareValue,div_eq_mul_inv]
    tauto
  have angle := Toolkit.hasDerivAt_artanh_sqrt_quadratic_div_const_mul (env "a") (env "b") (env "c") t hb pos ct lo hi
  simp only [Toolkit.sqrtOverCTimesXValue,Toolkit.sqrtOfAPlusBTimesSquareValue,div_eq_mul_inv,mul_inv_rev] at angle
  have nzrat := Toolkit.sqrtOverCTimesXValue_ne_zero (env "a") (env "b") (env "c") t pos ct
  simp only [Toolkit.sqrtOverCTimesXValue,Toolkit.sqrtOfAPlusBTimesSquareValue,div_eq_mul_inv,mul_inv_rev] at nzrat
  have nz : Real.artanh (Real.sqrt (env "a"+env "b"*t^2)*(t⁻¹*(env "c")⁻¹)) ≠ 0 := by
    simp only [Toolkit.sqrtOverCTimesXValue,Toolkit.sqrtOfAPlusBTimesSquareValue,div_eq_mul_inv,mul_inv_rev] at lo hi
    rw [ne_eq,Real.artanh_eq_zero_iff]
    grind
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z h
    norm_num [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign,rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm,m1] at h ⊢
    have phase : Real.sqrt (env "a"+env "b"*z^2)*(z⁻¹*(env "c")⁻¹) ≠ 0 := by
      simp
      grind
    have nza : Real.artanh (Real.sqrt (env "a"+env "b"*z^2)*(z⁻¹*(env "c")⁻¹)) ≠ 0 := by
      rw [ne_eq,Real.artanh_eq_zero_iff]
      grind
    grind
  · have p := (hasDerivAt_zpow (m+1) _ (Or.inl nz)).comp t angle
    norm_num [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign,rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm,m1]
    apply (p.mul_const ((env "m"+1)⁻¹*(env "c")⁻¹)).congr_deriv
    simp only [add_sub_cancel_right,Int.cast_add,Int.cast_one]
    rw [← em]
    have hn := (mul_ne_zero_iff.mp ct).1
    field_simp [hn,no]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology

noncomputable def Section07_03_07.sampleWithACDTwoAndBNZero (s : String) : ℝ :=
  if s ∈ ["a","c","d"] then 2 else if s ∈ ["b","n"] then 0 else 1

noncomputable def Section07_03_07.sampleWithGivenABAndMTwo (a b : ℝ) (s:String) : ℝ :=
  if s="a" then a else if s="b" then b else if s="m" then 2 else 1

theorem Section07_03_07.eventually_sqrt_quotient_between_near_two : ∀ᶠ w:ℝ in 𝓝 2, 0<w ∧ 0< -3+w^2 ∧
    -1<Real.sqrt (-3+w^2)*w⁻¹ ∧ Real.sqrt (-3+w^2)*w⁻¹<1 := by
  have c : ContinuousAt (fun w:ℝ => -3+w^2) 2 := by fun_prop
  have g : ContinuousAt (fun w:ℝ => Real.sqrt (-3+w^2)*w⁻¹) 2 := by fun_prop (disch := norm_num)
  exact (eventually_gt_nhds (by norm_num)).and ((c.tendsto.eventually (eventually_gt_nhds (by norm_num))).and
    ((g.tendsto.eventually (eventually_gt_nhds (by norm_num))).and (g.tendsto.eventually (eventually_lt_nhds (by norm_num)))))

theorem Section07_03_07.artanh_half_ne_zero : Real.artanh (2:ℝ)⁻¹ ≠ 0 := by
  rw [ne_eq,Real.artanh_eq_zero_iff]
  norm_num

theorem Section07_03_07.arccoth_radical_power_applies_somewhere_real : ∃ (env : String → ℝ) (t : ℝ),
    (∀ g ∈ rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions, g.Holds FieldInterpretation.real env) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.body) ∧
    eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.body ≠ 0 := by
  refine ⟨(sampleWithGivenABAndMTwo (-3) 1),2,?_,?_,?_⟩
  · norm_num [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,sampleWithACDTwoAndBNZero,sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · filter_upwards [eventually_sqrt_quotient_between_near_two] with w h
    obtain ⟨pos,r,lo,hi⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,sampleWithACDTwoAndBNZero,sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real,pos.ne',r.le,nz,sub_eq_add_neg] at lo hi r nz ⊢
    all_goals grind
  · norm_num [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,sampleWithACDTwoAndBNZero,sampleWithGivenABAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real,Real.arctan_eq_zero_iff,artanh_half_ne_zero,Real.log_ne_zero_of_pos_of_ne_one]
    have h := artanh_half_ne_zero
    have h₂ := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem Section07_03_07.result_eq_neg_corrected_sign_result (env : String → ℝ) (w : ℝ) :
    eval FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.result =
    -eval FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.result := by
  simp [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign,eval,FieldInterpretation.real]

/-- At every defined point the real ArcCoth and its denominator are nonzero.
Consequently no extra guards can make the original sign valid on a usable domain. -/
theorem Section07_03_07.not_hasDerivAt_arccoth_power_rule_result (env : String → ℝ) (t : ℝ)
    (gs : ∀ g ∈ rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions, g.Holds FieldInterpretation.real env)
    (hs : ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.body) :
    ¬ HasDerivAt (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.result)
        (eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.body) t := by
  have ds := (rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign_holds_real_integer_exponents env
    (fun g hg => gs g (by simp [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign,rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm] at hg ⊢; tauto)) t hs).2
  intro original
  have neg := ds.neg
  have eqFun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.result) =
      fun w => -eval FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.result :=
    funext (result_eq_neg_corrected_sign_result env)
  rw [eqFun] at original
  have eq : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.body =
      -eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.body := original.unique neg
  have zero : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.body = 0 := by linarith
  have h := hs.self_of_nhds
  rcases hm : intValue? (env "m") with _ | m
  · simp [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,Defined,eval,FieldInterpretation.real,hm] at h
  norm_num [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm,Defined,eval,FieldInterpretation.real,hm] at h zero
  have arg : Real.sqrt (env "a"+env "b"*t^2)*(t⁻¹*(env "c")⁻¹) ≠ 0 := by
    simp
    grind
  have nz : Real.artanh (Real.sqrt (env "a"+env "b"*t^2)*(t⁻¹*(env "c")⁻¹)) ≠ 0 := by
    rw [ne_eq,Real.artanh_eq_zero_iff]
    grind
  grind [zpow_ne_zero]

/-- A concrete admissible centre with a nonzero integrand is supplied by the
applicability witness. It refutes the exact original real rule. -/
theorem rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_not_holds_real_integer_exponents : ¬ rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.Holds .real := by
  obtain ⟨env,t,gs,hs,_⟩ := Section07_03_07.arccoth_radical_power_applies_somewhere_real
  intro rule
  exact Section07_03_07.not_hasDerivAt_arccoth_power_rule_result env t gs hs (rule env gs t hs).2

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule002ArccothOfBinomialReduction_holds_real_integer_exponents : rubi07_03_07Rule002ArccothOfBinomialReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule002ArccothOfBinomialReduction.conditions rubi07_03_07Rule002ArccothOfBinomialReduction.body rubi07_03_07Rule002ArccothOfBinomialReduction.result rubi07_03_07Rule002ArccothOfBinomialReduction.integrals
  intro env _ t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi07_03_07Rule002ArccothOfBinomialReduction,Defined,eval,FieldInterpretation.real,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (t : ℝ) (h : Defined FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule002ArccothOfBinomialReduction.body) :
      (n<0 → t≠0) ∧ 1 +- (env "a")^2 + -(2*env "a"*env "b"*t^n) + -((env "b")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt
      (fun z => Real.artanh (env "a"+env "b"*z^n)⁻¹)
        ((env "b"*((n:ℝ)*t^(n-1))) / (1 - (env "a" + env "b" * t^n)^2)) t := by
    norm_num [rubi07_03_07Rule002ArccothOfBinomialReduction,Defined,eval,FieldInterpretation.real,hn] at h
    have dn : n<0 → t≠0 := by tauto
    have u : HasDerivAt (fun z => env "a"+env "b"*z^n) (env "b"*((n:ℝ)*t^(n-1))) t :=
      (((hasDerivAt_zpow n t (by by_cases ne:t=0; exact Or.inr (by by_contra! h; exact dn h ne); exact Or.inl ne)).const_mul (env "b")).const_add (env "a"))
    have nz : env "a"+env "b"*t^n ≠ 0 := by tauto
    obtain ⟨nzD,dd⟩ := Toolkit.hasDerivAt_artanh_inv_and_ne_zero u nz (by tauto) (by tauto)
    refine ⟨dn,?_,dd⟩
    convert nzD using 1; ring
  obtain ⟨dom,nz,ang⟩ := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_07Rule002ArccothOfBinomialReduction,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [rubi07_03_07Rule002ArccothOfBinomialReduction,Defined,eval,FieldInterpretation.real,hn,h2,Toolkit.real_zpow_two_mul] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rubi07_03_07Rule002ArccothOfBinomialReduction,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hn,h2] at h ⊢
    tauto
  · have s := slopes (rubi07_03_07Rule002ArccothOfBinomialReduction.integrals[0]!) (by simp [rubi07_03_07Rule002ArccothOfBinomialReduction])
    norm_num [rubi07_03_07Rule002ArccothOfBinomialReduction,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hn,h2,Toolkit.real_zpow_two_mul] at s ⊢
    apply (((hasDerivAt_id t).mul ang).add (s.const_mul (env "b"*env "n")).neg).congr_deriv
    simp only [id_eq,one_mul]
    rw [en]
    have eq : 1 +- (env "a")^2 + -(2*env "a"*env "b"*t^n) + -((env "b")^2*(t^n)^2) = 1 - (env "a" + env "b" * t^n)^2 := by ring
    rw [eq,div_eq_mul_inv]
    linear_combination (env "b") * (1-(env "a"+env "b"*t^n)^2)⁻¹ * (Toolkit.mul_int_mul_zpow_sub_one t n dom)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_real_integer_exponents : rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.result rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals
  intro env guards t source
  have dep := guards _ (show rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions[1]! ∈ rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions by simp [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting])
  norm_num [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Condition.Holds,Defined,eval,FieldInterpretation.real] at dep
  have atPt := source.self_of_nhds
  rcases hm : intValue? (env "m") with _ | m
  · simp [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Defined,eval,FieldInterpretation.real,hm] at atPt
  norm_num [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Defined,eval,FieldInterpretation.real,hm] at atPt
  have pos : 0 < env "a"+env "b"*t^2 := by
    by_contra! h
    grind [Real.sqrt_eq_zero_of_nonpos]
  have pos₂ : 0 < env "d"+env "e"*t^2 := by
    by_contra! h
    grind [Real.sqrt_eq_zero_of_nonpos]
  have coef := Toolkit.hasDerivAt_sqrt_ratio_zero_of_proportional (env "a") (env "b") (env "d") (env "e") t (by linarith) pos pos₂
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm] at h ⊢
    tauto
  · filter_upwards [source] with z h
    norm_num [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm] at h ⊢
    tauto
  · have s := slopes (rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals[0]!) (by simp [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting])
    norm_num [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm] at s ⊢
    apply (coef.mul s).congr_deriv
    have rootnz := (Real.sqrt_pos.mpr pos).ne'
    field_simp [rootnz]
    all_goals ring

end

section
open OSR OSR.Calculus

/-- Formula-only erratum for review. The logarithm of the absolute value covers
both real components of ArcCoth. -/
def rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrectedLogSign : CalculusRule := {rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm with
  id := rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.id ++ "CorrectedLogSign"
  result := match rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.result with
    | .app2 .mul (.app2 .mul (.int (-1)) k) (.app1 .ln u) => Toolkit.productExpression k (Toolkit.logarithmExpression (.app1 .abs u))
    | e => e,
  conditions := [.eq (.var "b") (Toolkit.powerExpression (.var "c") (.int (2)))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus Filter Topology

noncomputable def Section07_03_07.sampleWithGivenAToEAndMTwo (A B C D E : ℝ) (s:String) : ℝ :=
  if s="a" then A else if s="b" then B else if s="c" then C else if s="d" then D else if s="e" then E else if s="m" then 2 else 1

theorem Section07_03_07.eventually_sqrt_quotient_between_near_two_duplicate : ∀ᶠ w:ℝ in 𝓝 2, 0<w ∧ 0< -3+w^2 ∧
    -1<Real.sqrt (-3+w^2)*w⁻¹ ∧ Real.sqrt (-3+w^2)*w⁻¹<1 := by
  have c : ContinuousAt (fun w:ℝ => -3+w^2) 2 := by fun_prop
  have g : ContinuousAt (fun w:ℝ => Real.sqrt (-3+w^2)*w⁻¹) 2 := by fun_prop (disch := norm_num)
  exact (eventually_gt_nhds (by norm_num)).and ((c.tendsto.eventually (eventually_gt_nhds (by norm_num))).and
    ((g.tendsto.eventually (eventually_gt_nhds (by norm_num))).and (g.tendsto.eventually (eventually_lt_nhds (by norm_num)))))

theorem Section07_03_07.artanh_ne_zero_of_pos_of_lt_one {q : ℝ} (l : 0<q) (h : q<1) : Real.artanh q ≠ 0 := by
  rw [ne_eq,Real.artanh_eq_zero_iff]
  grind

theorem Section07_03_07.arccoth_log_root_applies_somewhere_real : ∃ (ρ : String → ℝ) (t : ℝ),
    (∀ g ∈ rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.conditions, g.Holds FieldInterpretation.real ρ) ∧
    (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update ρ "x" w) rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.body) ∧
    eval FieldInterpretation.real (Function.update ρ "x" t) rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.body ≠ 0 := by
  refine ⟨sampleWithGivenAToEAndMTwo (-3) 1 1 (-12) 4,2,?_,?_,?_⟩
  · norm_num [rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm,sampleWithGivenAToEAndMTwo,Condition.Holds,Defined,eval,FieldInterpretation.real]
  · filter_upwards [eventually_sqrt_quotient_between_near_two_duplicate] with w h
    obtain ⟨pos,r,lo,hi⟩ := h
    have nz := (Real.sqrt_pos.mpr r).ne'
    norm_num [rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm,sampleWithGivenAToEAndMTwo,Defined,eval,FieldInterpretation.real,sub_eq_add_neg] at *
    grind [artanh_ne_zero_of_pos_of_lt_one,Real.artanh_eq_zero_iff]
  · have half := artanh_ne_zero_of_pos_of_lt_one (by norm_num : 0 < (2:ℝ)⁻¹) (by norm_num)
    have third := artanh_ne_zero_of_pos_of_lt_one (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num)
    norm_num [rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm,sampleWithGivenAToEAndMTwo,eval,FieldInterpretation.real,Real.arctan_eq_zero_iff] at *
    all_goals grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrectedLogSign_holds_real_integer_exponents : rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrectedLogSign.Holds .real := by
  intro ρ gs t hs
  have hc : ρ "c" ≠ 0 := by
    have h := hs.self_of_nhds
    norm_num [rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrectedLogSign,rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm,Defined,eval,FieldInterpretation.real] at h
    tauto
  have hb := gs (.eq (.var "b") (Toolkit.powerExpression (.var "c") (.int (2)))) (by simp [rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrectedLogSign])
  replace gs : ∀ g ∈ rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.conditions, g.Holds FieldInterpretation.real ρ := by
    simp only [rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    refine ⟨hb,?_,?_⟩
    · norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hb ⊢
      simp [hb,hc]
    · norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real,hc]
  obtain ⟨nz,ang,cn,_⟩ := Toolkit.artanh_sqrt_quadratic_div_ne_zero_and_hasDerivAt ρ t gs hs.self_of_nhds
  refine ⟨?_,?_⟩
  · filter_upwards [hs] with w hw
    have facts := Toolkit.artanh_sqrt_quadratic_div_ne_zero_and_hasDerivAt ρ w gs hw
    norm_num [rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrectedLogSign,rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm,Defined,eval,FieldInterpretation.real] at hw ⊢
    grind [abs_pos.mpr facts.1]
  · have hd := ((Real.hasDerivAt_log nz).comp t ang).const_mul ((ρ "c")⁻¹)
    norm_num [rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedFormCorrectedLogSign,rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm,eval,FieldInterpretation.real,Real.log_abs]
    apply hd.congr_deriv
    field_simp [cn]

theorem Section07_03_07.not_hasDerivAt_one_over_arccoth_rule_result (ρ : String → ℝ) (t:ℝ)
    (gs : ∀ g ∈ rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.conditions, g.Holds FieldInterpretation.real ρ)
    (hs : ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update ρ "x" w) rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.body) :
    ¬ HasDerivAt (fun w => eval FieldInterpretation.real (Function.update ρ "x" w) rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.result)
      (eval FieldInterpretation.real (Function.update ρ "x" t) rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.body) t := by
  obtain ⟨nz,ang,cn,rn⟩ := Toolkit.artanh_sqrt_quadratic_div_ne_zero_and_hasDerivAt ρ t gs hs.self_of_nhds
  have hd := (((Real.hasDerivAt_log nz).comp t ang).const_mul ((ρ "c")⁻¹)).neg
  intro proposed
  norm_num [rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm,eval,FieldInterpretation.real] at proposed
  have same := proposed.unique hd
  dsimp only at same nz
  have impossible (u r c : ℝ) (nu:u≠0) (nr:r≠0) (nc:c≠0)
      (eq : u⁻¹*r⁻¹ = -(c⁻¹*(u⁻¹*(c*r⁻¹)))) : False := by
    field_simp [nu,nr,nc] at eq
    linarith
  exact impossible _ _ _ nz rn cn same

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm_not_holds_real_integer_exponents : ¬ rubi07_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccothOfQuotientOfXBySqrtQuadraticBinomialClosedForm.Holds .real := by
  obtain ⟨ρ,t,gs,hs,_⟩ := Section07_03_07.arccoth_log_root_applies_somewhere_real
  intro rule
  exact Section07_03_07.not_hasDerivAt_one_over_arccoth_rule_result ρ t gs hs (rule ρ gs t hs).2

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K) (E : String → K)

theorem rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_real_integer_exponents : rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.Holds .real := Toolkit.mul_power_reciprocal_affine_holds _ .arctanh _

theorem rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_complex_integer_exponents : rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.Holds .complex := Toolkit.mul_power_reciprocal_affine_holds _ .arctanh _

end

section
open OSR OSR.Calculus Filter Topology

/-- The real rule fails at a=3, b=1, c=1 and x=-1. -/
theorem rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm_not_holds_real_integer_exponents : ¬ CalculusRule.HoldsForIntegerExponentsWithHeads rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm.heads rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm .real := by
  refine fun h => (?_ : ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm.conditions rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm.body rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm.result)
    (h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm.heads]))
  let env : String → ℝ := fun s => if s = "a" then 3 else if s = "b" then 1 else if s = "c" then 1 else 0
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined env (-1) ?_ ?_ ?_
  · intro c hc
    simp only [rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    rcases hc with rfl | rfl | rfl <;> norm_num [Condition.Holds, Defined, eval, FieldInterpretation.real, env, h2]
  · filter_upwards [isOpen_Ioo.mem_nhds (show (-5/4 : ℝ) < -1 ∧ (-1 : ℝ) < -3/4 by norm_num)] with w hw
    have hwneg : w < 0 := by linarith [hw.2]
    have hpos : 0 < 3 + w ^ 2 := by positivity
    have hspos : 0 < Real.sqrt (3+w^2) := Real.sqrt_pos.2 hpos
    have hsq := Real.sq_sqrt hpos.le
    have hgt : -w < Real.sqrt (3+w^2) := by nlinarith
    have hargneg : w * (Real.sqrt (3+w^2))⁻¹ < 0 := mul_neg_of_neg_of_pos hwneg (inv_pos.mpr hspos)
    have harglower : -1 < w * (Real.sqrt (3+w^2))⁻¹ := by
      have hh : -1 * Real.sqrt (3+w^2) < w := by linarith
      have hd := (lt_div_iff₀ hspos).2 hh
      simpa [div_eq_mul_inv] using hd
    have hargupper : w * (Real.sqrt (3+w^2))⁻¹ < 1 := by linarith
    have hatneg : Real.artanh (w * (Real.sqrt (3+w^2))⁻¹) < 0 := Real.artanh_neg ⟨harglower,hargneg⟩
    have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
    simp [rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm, Toolkit.sqrtOfAPlusBTimesXSquared, Toolkit.cxOverSqrtOfAPlusBTimesXSquared, Toolkit.arctanhOfCxOverSqrtOfAPlusBTimesXSquared, Toolkit.reciprocalExpression, Toolkit.squareExpression, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.variableX, Toolkit.variableExpression, Defined, eval, FieldInterpretation.real, env, Function.update, h2, hm1, hpos.le, hspos.ne', harglower, hargupper, ne_of_lt hatneg]
  · have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
    simp [rubi07_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanhOfQuotientOfXBySqrtQuadraticBinomialClosedForm, Toolkit.sqrtOfAPlusBTimesXSquared, Toolkit.cxOverSqrtOfAPlusBTimesXSquared, Toolkit.arctanhOfCxOverSqrtOfAPlusBTimesXSquared, Toolkit.reciprocalExpression, Toolkit.squareExpression, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.variableX, Toolkit.variableExpression, Defined, eval, FieldInterpretation.real, env, Function.update, h2, hm1]
    have hn : Real.artanh (-(1/2 : ℝ)) < 0 := Real.artanh_neg (by norm_num)
    norm_num at *
    exact hn.le

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 10104
  description := "RUBI 7.3.4 #17"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:17" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#17"

/-- integration.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 10105
  description := "RUBI 7.3.4 #21"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent:21" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 Miscellaneous inverse hyperbolic tangent.m#21"

/-- integration.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 10201
  description := "RUBI 7.3.7 #17"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:17" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#17"

/-- integration.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.pow (.app1 .arctanh (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (.var "b") (.pow (.var "c") (.int 2)),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 10202
  description := "RUBI 7.3.7 #21"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:21" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent.m#21"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04_holds_real_integer_exponents : rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.conditions rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.body rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.result rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.integrals
  intro env hc t hF
  rcases hk : intValue? (env "n") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, hk] at h
  have h_n : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk
  have e2 : intValue? (2 * env "n") = some (2 * k) := (intValue?_eq_some_iff _ _).2 (by rw [h_n]; push_cast; ring)
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hsq : ∀ w : ℝ, w ^ (2 * k) = (w ^ k) ^ 2 := fun w => by rw [mul_comm, zpow_mul]; norm_cast
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.body → (k < 0 → w ≠ 0) ∧ -1 < (env "a" + env "b" * w ^ k) ∧ (env "a" + env "b" * w ^ k) < 1 := by
    intro w h
    simp [rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, hk] at h
    first | exact h | tauto | (trace_state; sorry)
  have hDnz : ∀ w, -1 < (env "a" + env "b" * w ^ k) → (env "a" + env "b" * w ^ k) < 1 → (1 - (env "a" + env "b" * w ^ k) ^ 2) ≠ 0 := by
    intro w h1 h2; nlinarith
  obtain ⟨hw0, hd1, hd2⟩ := hBody t hF.self_of_nhds
  have hor : t ≠ 0 ∨ 0 ≤ k := by
    by_cases h : k < 0
    · exact Or.inl (hw0 h)
    · exact Or.inr (by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk, e2, i2, im1, hsq]
    have hA1 := hb.1
    have hA2 : 2 * k < 0 → ¬ w = 0 := fun h => hb.1 (by omega)
    have hDw : (1 - (env "a" + env "b" * w ^ k) ^ 2) ≠ 0 := hDnz w hb.2.1 hb.2.2
    refine ⟨hA1, ?_⟩
    try refine ⟨⟨hA1, hA2⟩, ?_⟩
    try refine ⟨hA2, ?_⟩
    intro h0; apply hDw; linear_combination h0
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk]
    first | done | tauto | (trace_state; sorry)
  · simp only [rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t ^ k * (1 - (env "a" + env "b" * t ^ k) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk, e2, i2, im1, hsq]
      first | ring1 | (left; ring1) | trivial | simp | (trace_state; sorry)
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.result) =
        fun w => w * Real.artanh (env "a" + env "b" * w ^ k) + -1 * env "b" * env "n" * Φ "I1" w := by
      funext w; simp [rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.body = Real.artanh (env "a" + env "b" * t ^ k) := by
      simp [rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04, eval, FieldInterpretation.real, hk]
    rw [hfun, hEF]
    have hu : HasDerivAt (fun w => (env "a" + env "b" * w ^ k)) (env "b" * ((k : ℝ) * t ^ (k - 1))) t := by
      simpa using (((hasDerivAt_zpow k t hor).const_mul (env "b")).const_add (env "a"))
    have hA := (Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hu
    refine (((hasDerivAt_id t).mul hA).add (hΦ'.const_mul _)).congr_deriv ?_
    have tk := Toolkit.int_mul_zpow_pred t k
    rw [h_n]
    simp only [id, one_mul, Function.comp_def]
    generalize (1 - (env "a" + env "b" * t ^ k) ^ 2)⁻¹ = Q
    linear_combination (env "b" * Q) * tk

theorem rubi07_03_07Rule001ArctanhOfBinomialReduction_holds_real_integer_exponents : rubi07_03_07Rule001ArctanhOfBinomialReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule001ArctanhOfBinomialReduction.conditions rubi07_03_07Rule001ArctanhOfBinomialReduction.body rubi07_03_07Rule001ArctanhOfBinomialReduction.result rubi07_03_07Rule001ArctanhOfBinomialReduction.integrals
  intro env hc t hF
  rcases hk : intValue? (env "n") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule001ArctanhOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk] at h
  have h_n : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk
  have e2 : intValue? (2 * env "n") = some (2 * k) := (intValue?_eq_some_iff _ _).2 (by rw [h_n]; push_cast; ring)
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hsq : ∀ w : ℝ, w ^ (2 * k) = (w ^ k) ^ 2 := fun w => by rw [mul_comm, zpow_mul]; norm_cast
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule001ArctanhOfBinomialReduction.body → (k < 0 → w ≠ 0) ∧ -1 < (env "a" + env "b" * w ^ k) ∧ (env "a" + env "b" * w ^ k) < 1 := by
    intro w h
    simp [rubi07_03_07Rule001ArctanhOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk] at h
    first | exact h | tauto | (trace_state; sorry)
  have hDnz : ∀ w, -1 < (env "a" + env "b" * w ^ k) → (env "a" + env "b" * w ^ k) < 1 → (1 - (env "a" + env "b" * w ^ k) ^ 2) ≠ 0 := by
    intro w h1 h2; nlinarith
  obtain ⟨hw0, hd1, hd2⟩ := hBody t hF.self_of_nhds
  have hor : t ≠ 0 ∨ 0 ≤ k := by
    by_cases h : k < 0
    · exact Or.inl (hw0 h)
    · exact Or.inr (by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule001ArctanhOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk, e2, i2, im1, hsq]
    have hA1 := hb.1
    have hA2 : 2 * k < 0 → ¬ w = 0 := fun h => hb.1 (by omega)
    have hDw : (1 - (env "a" + env "b" * w ^ k) ^ 2) ≠ 0 := hDnz w hb.2.1 hb.2.2
    refine ⟨hA1, ?_⟩
    try refine ⟨⟨hA1, hA2⟩, ?_⟩
    try refine ⟨hA2, ?_⟩
    intro h0; apply hDw; linear_combination h0
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rubi07_03_07Rule001ArctanhOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk]
    first | done | tauto | (trace_state; sorry)
  · simp only [rubi07_03_07Rule001ArctanhOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t ^ k * (1 - (env "a" + env "b" * t ^ k) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk, e2, i2, im1, hsq]
      first | ring1 | (left; ring1) | trivial | simp | (trace_state; sorry)
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule001ArctanhOfBinomialReduction.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule001ArctanhOfBinomialReduction.result) =
        fun w => w * Real.artanh (env "a" + env "b" * w ^ k) + -1 * env "b" * env "n" * Φ "I1" w := by
      funext w; simp [rubi07_03_07Rule001ArctanhOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule001ArctanhOfBinomialReduction.body = Real.artanh (env "a" + env "b" * t ^ k) := by
      simp [rubi07_03_07Rule001ArctanhOfBinomialReduction, eval, FieldInterpretation.real, hk]
    rw [hfun, hEF]
    have hu : HasDerivAt (fun w => (env "a" + env "b" * w ^ k)) (env "b" * ((k : ℝ) * t ^ (k - 1))) t := by
      simpa using (((hasDerivAt_zpow k t hor).const_mul (env "b")).const_add (env "a"))
    have hA := (Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hu
    refine (((hasDerivAt_id t).mul hA).add (hΦ'.const_mul _)).congr_deriv ?_
    have tk := Toolkit.int_mul_zpow_pred t k
    rw [h_n]
    simp only [id, one_mul, Function.comp_def]
    generalize (1 - (env "a" + env "b" * t ^ k) ^ 2)⁻¹ = Q
    linear_combination (env "b" * Q) * tk

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion_holds_real_integer_exponents : rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.conditions rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.body rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.result rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | k_n
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto | (trace_state; sorry))
  · exact Eventually.of_forall fun w => by simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
  · simp only [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hb
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.result) =
        fun w => eval FieldInterpretation.real env (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) * Φ "I1" w + eval FieldInterpretation.real env (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) * Φ "I2" w := by
      funext w; simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    rw [Toolkit.artanh_eq_half_log_sub_half_log]
    · ring_nf
    all_goals (first | tauto | linarith | (trace_state; sorry))

theorem rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04_holds_real_integer_exponents : rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04.conditions rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04.body rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04.result rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04.integrals
  intro env hc t hF
  rcases hk_n : intValue? (env "n") with _ | k_n
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto | (trace_state; sorry))
  · exact Eventually.of_forall fun w => by simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
  · simp only [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n] at hb
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04.result) =
        fun w => eval FieldInterpretation.real env (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) * Φ "I1" w + eval FieldInterpretation.real env (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) * Φ "I2" w := by
      funext w; simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansionCopyFrom07_03_04, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_n]
    rw [Toolkit.artanh_eq_half_log_sub_half_log]
    · ring_nf
    all_goals (first | tauto | linarith | (trace_state; sorry))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04_holds_real_integer_exponents : rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04.conditions rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04.body rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04.result rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    rcases hq : intValue? (env "c" + env "d" * w) with _ | q <;>
    simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, i2, im1, hq] at hw ⊢ <;>
    first | (refine ⟨?_, ?_⟩ <;> first | tauto | linarith | (refine ⟨by tauto, ?_⟩; linarith)) | (constructor <;> first | tauto | linarith) | linarith | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04.result) =
        fun w => 1 / 2 * Φ "I1" w - 1 / 2 * Φ "I2" w := by
      funext w; simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]; ring
    rw [hfun]
    refine ((hΦ1.const_mul (1 / 2)).sub (hΦ2.const_mul (1 / 2))).congr_deriv ?_
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" + env "d" * t) with _ | q <;>
    simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, i2, im1, hq] at ht ⊢
    have h1 : -1 < env "a" + env "b" * env "f" ^ q := by tauto
    have h2 : env "a" + env "b" * env "f" ^ q < 1 := by tauto
    rw [Toolkit.artanh_eq_half_log_sub_half_log _ h1 h2, show 1 + env "a" + env "b" * env "f" ^ q = 1 + (env "a" + env "b" * env "f" ^ q) by ring,
      show 1 + -env "a" + -(env "b" * env "f" ^ q) = 1 - (env "a" + env "b" * env "f" ^ q) by ring]
    ring

theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04_holds_real_integer_exponents : rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04.conditions rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04.body rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04.result rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, hk_m] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    rcases hq : intValue? (env "c" + env "d" * w) with _ | q <;>
    simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hq] at hw ⊢ <;>
    first | (refine ⟨?_, ?_⟩ <;> first | tauto | linarith | (refine ⟨by tauto, ?_⟩; linarith)) | (constructor <;> first | tauto | linarith) | linarith | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04.result) =
        fun w => 1 / 2 * Φ "I1" w - 1 / 2 * Φ "I2" w := by
      funext w; simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]; ring
    rw [hfun]
    refine ((hΦ1.const_mul (1 / 2)).sub (hΦ2.const_mul (1 / 2))).congr_deriv ?_
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" + env "d" * t) with _ | q <;>
    simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hq] at ht ⊢
    have h1 : -1 < env "a" + env "b" * env "f" ^ q := by tauto
    have h2 : env "a" + env "b" * env "f" ^ q < 1 := by tauto
    rw [Toolkit.artanh_eq_half_log_sub_half_log _ h1 h2, show 1 + env "a" + env "b" * env "f" ^ q = 1 + (env "a" + env "b" * env "f" ^ q) by ring,
      show 1 + -env "a" + -(env "b" * env "f" ^ q) = 1 - (env "a" + env "b" * env "f" ^ q) by ring]
    ring

theorem rubi07_03_07Rule007ArctanhOfLinearInExpExpansion_holds_real_integer_exponents : rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.conditions rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.body rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.result rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule007ArctanhOfLinearInExpExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    rcases hq : intValue? (env "c" + env "d" * w) with _ | q <;>
    simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hq] at hw ⊢ <;>
    first | (refine ⟨?_, ?_⟩ <;> first | tauto | linarith | (refine ⟨by tauto, ?_⟩; linarith)) | (constructor <;> first | tauto | linarith) | linarith | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi07_03_07Rule007ArctanhOfLinearInExpExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.result) =
        fun w => 1 / 2 * Φ "I1" w - 1 / 2 * Φ "I2" w := by
      funext w; simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]; ring
    rw [hfun]
    refine ((hΦ1.const_mul (1 / 2)).sub (hΦ2.const_mul (1 / 2))).congr_deriv ?_
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" + env "d" * t) with _ | q <;>
    simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hq] at ht ⊢
    have h1 : -1 < env "a" + env "b" * env "f" ^ q := by tauto
    have h2 : env "a" + env "b" * env "f" ^ q < 1 := by tauto
    rw [Toolkit.artanh_eq_half_log_sub_half_log _ h1 h2, show 1 + env "a" + env "b" * env "f" ^ q = 1 + (env "a" + env "b" * env "f" ^ q) by ring,
      show 1 + -env "a" + -(env "b" * env "f" ^ q) = 1 - (env "a" + env "b" * env "f" ^ q) by ring]
    ring

theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion_holds_real_integer_exponents : rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.conditions rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.body rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.result rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    rcases hq : intValue? (env "c" + env "d" * w) with _ | q <;>
    simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hq] at hw ⊢ <;>
    first | (refine ⟨?_, ?_⟩ <;> first | tauto | linarith | (refine ⟨by tauto, ?_⟩; linarith)) | (constructor <;> first | tauto | linarith) | linarith | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.result) =
        fun w => 1 / 2 * Φ "I1" w - 1 / 2 * Φ "I2" w := by
      funext w; simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]; ring
    rw [hfun]
    refine ((hΦ1.const_mul (1 / 2)).sub (hΦ2.const_mul (1 / 2))).congr_deriv ?_
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" + env "d" * t) with _ | q <;>
    simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hq] at ht ⊢
    have h1 : -1 < env "a" + env "b" * env "f" ^ q := by tauto
    have h2 : env "a" + env "b" * env "f" ^ q < 1 := by tauto
    rw [Toolkit.artanh_eq_half_log_sub_half_log _ h1 h2, show 1 + env "a" + env "b" * env "f" ^ q = 1 + (env "a" + env "b" * env "f" ^ q) by ring,
      show 1 + -env "a" + -(env "b" * env "f" ^ q) = 1 - (env "a" + env "b" * env "f" ^ q) by ring]
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04_holds_real_integer_exponents : rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.conditions rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.body rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.result rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, hk_m] at h
  have hbd : env "b" * env "d" = env "a" * env "e" := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0)) (by simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04])
    simp [Condition.Holds, Defined, eval] at h; linear_combination h
  have hpt : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.body →
      0 < env "a" + env "b" * w ^ 2 ∧ 0 < env "d" + env "e" * w ^ 2 := by
    intro w hw
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, i2, im1, hk_m] at hw
    have k1 : Real.sqrt (env "a" + env "b" * w ^ 2) ≠ 0 := by tauto
    have k2 : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    exact ⟨Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm k1)),
      Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm k2))⟩
  have hK : ∀ w, 0 < env "a" + env "b" * w ^ 2 → 0 < env "d" + env "e" * w ^ 2 → 0 < env "a" + env "b" * t ^ 2 → 0 < env "d" + env "e" * t ^ 2 →
      Real.sqrt (env "a" + env "b" * w ^ 2) * (Real.sqrt (env "d" + env "e" * w ^ 2))⁻¹ = Real.sqrt (env "a" + env "b" * t ^ 2) * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
    intro w h1 h2 h3 h4
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← Real.sqrt_div' _ h2.le, ← Real.sqrt_div' _ h4.le]
    congr 1
    rw [div_eq_div_iff h2.ne' h4.ne']
    linear_combination (w ^ 2 - t ^ 2) * hbd
  obtain ⟨hA0, hD0⟩ := hpt t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, i2, im1, hk_m] at hw ⊢
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hpt w hw
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m]
    first | exact ⟨h1.le, h2.le, (Real.sqrt_pos.2 h2).ne'⟩ | (trace_state; sorry)
  · simp only [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hev : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04.result) =ᶠ[𝓝 t]
        fun w => Real.sqrt (env "a" + env "b" * t ^ 2) * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ * Φ "I1" w := by
      filter_upwards [hF] with w hw
      obtain ⟨h1, h2⟩ := hpt w hw
      simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      first | exact Or.inl rfl | (left; exact hK w h1 h2 hA0 hD0) | (rw [hK w h1 h2 hA0 hD0]) | (trace_state; sorry)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    refine (hΦ.const_mul _).congr_deriv ?_
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, eval, FieldInterpretation.real, i2, im1, hk_m]
    have hsA : Real.sqrt (env "a" + env "b" * t ^ 2) ≠ 0 := (Real.sqrt_pos.2 hA0).ne'
    have hsD : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 := (Real.sqrt_pos.2 hD0).ne'
    first | (field_simp) | (trace_state; sorry)

theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_real_integer_exponents : rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.result rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, Defined, eval, FieldInterpretation.real, hk_m] at h
  have hbd : env "b" * env "d" = env "a" * env "e" := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0)) (by simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting])
    simp [Condition.Holds, Defined, eval] at h; linear_combination h
  have hpt : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body →
      0 < env "a" + env "b" * w ^ 2 ∧ 0 < env "d" + env "e" * w ^ 2 := by
    intro w hw
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m] at hw
    have k1 : Real.sqrt (env "a" + env "b" * w ^ 2) ≠ 0 := by tauto
    have k2 : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    exact ⟨Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm k1)),
      Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm k2))⟩
  have hK : ∀ w, 0 < env "a" + env "b" * w ^ 2 → 0 < env "d" + env "e" * w ^ 2 → 0 < env "a" + env "b" * t ^ 2 → 0 < env "d" + env "e" * t ^ 2 →
      Real.sqrt (env "a" + env "b" * w ^ 2) * (Real.sqrt (env "d" + env "e" * w ^ 2))⁻¹ = Real.sqrt (env "a" + env "b" * t ^ 2) * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
    intro w h1 h2 h3 h4
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← Real.sqrt_div' _ h2.le, ← Real.sqrt_div' _ h4.le]
    congr 1
    rw [div_eq_div_iff h2.ne' h4.ne']
    linear_combination (w ^ 2 - t ^ 2) * hbd
  obtain ⟨hA0, hD0⟩ := hpt t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_m] at hw ⊢
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hpt w hw
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_m]
    first | exact ⟨h1.le, h2.le, (Real.sqrt_pos.2 h2).ne'⟩ | (trace_state; sorry)
  · simp only [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hev : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.result) =ᶠ[𝓝 t]
        fun w => Real.sqrt (env "a" + env "b" * t ^ 2) * (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ * Φ "I1" w := by
      filter_upwards [hF] with w hw
      obtain ⟨h1, h2⟩ := hpt w hw
      simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      first | exact Or.inl rfl | (left; exact hK w h1 h2 hA0 hD0) | (rw [hK w h1 h2 hA0 hD0]) | (trace_state; sorry)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    refine (hΦ.const_mul _).congr_deriv ?_
    simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, eval, FieldInterpretation.real, i2, im1, hk_m]
    have hsA : Real.sqrt (env "a" + env "b" * t ^ 2) ≠ 0 := (Real.sqrt_pos.2 hA0).ne'
    have hsD : Real.sqrt (env "d" + env "e" * t ^ 2) ≠ 0 := (Real.sqrt_pos.2 hD0).ne'
    first | (field_simp) | (trace_state; sorry)

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `artanh(c x / sqrt(a + c^2 x^2))` has derivative `c / sqrt(a + c^2 x^2)`. -/
theorem Section07_03_07.hasDerivAt_artanh_linear_div_sqrt_quadratic {a c t : ℝ} (hQ : 0 < a + c ^ 2 * t ^ 2)
    (h1 : -1 < c * t * (Real.sqrt (a + c ^ 2 * t ^ 2))⁻¹)
    (h2 : c * t * (Real.sqrt (a + c ^ 2 * t ^ 2))⁻¹ < 1) :
    HasDerivAt (fun w => Real.artanh (c * w * (Real.sqrt (a + c ^ 2 * w ^ 2))⁻¹))
      (c * (Real.sqrt (a + c ^ 2 * t ^ 2))⁻¹) t := by
  have hS0 : Real.sqrt (a + c ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hq : HasDerivAt (fun w => a + c ^ 2 * w ^ 2) (c ^ 2 * (2 * t)) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (c ^ 2)).const_add a
    simpa using this
  have hS := (Real.hasDerivAt_sqrt hQ.ne').comp t hq
  have hU := ((hasDerivAt_id' t).const_mul c).mul (hS.inv hS0)
  have hA := (Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t hU
  refine hA.congr_deriv ?_
  have hS2 : Real.sqrt (a + c ^ 2 * t ^ 2) ^ 2 = a + c ^ 2 * t ^ 2 := Real.sq_sqrt hQ.le
  have hU2 : (c * t * (Real.sqrt (a + c ^ 2 * t ^ 2))⁻¹) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_lt]; exact ⟨h1, h2⟩
  have h1u : 1 - (c * t * (Real.sqrt (a + c ^ 2 * t ^ 2))⁻¹) ^ 2 =
      a * (Real.sqrt (a + c ^ 2 * t ^ 2) ^ 2)⁻¹ := by
    field_simp
    rw [hS2]; ring
  have ha : a ≠ 0 := by
    intro h
    have : 0 < 1 - (c * t * (Real.sqrt (a + c ^ 2 * t ^ 2))⁻¹) ^ 2 := by linarith
    rw [h1u, h, zero_mul] at this
    exact lt_irrefl 0 this
  simp only [Pi.inv_apply, Function.comp_apply]
  rw [h1u]
  generalize Real.sqrt (a + c ^ 2 * t ^ 2) = S at hS0 hS2 ⊢
  rw [hS2]
  have hQ' : a + c ^ 2 * t ^ 2 ≠ 0 := hQ.ne'
  field_simp
  ring

theorem rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.body
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.result
  intro env hc t hF
  have hb : env "b" = env "c" ^ 2 := by
    have h := hc (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hW : env "c" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hcz, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hj1 : j ≠ -1 := by
    intro h; apply hm1; rw [hm, h]; norm_num
  have ep1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.body →
      0 < env "a" + env "c" ^ 2 * w ^ 2 ∧
        (-1 < env "c" * w * (Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2))⁻¹ ∧
          env "c" * w * (Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2))⁻¹ < 1) ∧
        (j < 0 →
          Real.artanh (env "c" * w * (Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2))⁻¹) ≠ 0) := by
    intro w h
    simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb] at h
    have hs : Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2) ≠ 0 := by tauto
    refine ⟨Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)), ?_, ?_⟩ <;>
      tauto
  obtain ⟨hQ, ⟨h1, h2⟩, hA0⟩ := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hQw, ⟨hw1, hw2⟩, hAw⟩ := hD w hw
    have hj : j + 1 < 0 → j < 0 := by omega
    simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hcz, hm1, hQw.le,
      (Real.sqrt_pos.mpr hQw).ne', hw1, hw2]
    exact fun h => hAw (hj h)
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.result) =
        fun w =>
          Real.artanh (env "c" * w * (Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2))⁻¹) ^ (j + 1) *
            (env "c" * (env "m" + 1))⁻¹ := by
      funext w
      simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.body =
        Real.artanh (env "c" * t * (Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2))⁻¹) ^ j *
          (Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2))⁻¹ := by
      simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
    rw [hfun, hEF]
    have hA := Section07_03_07.hasDerivAt_artanh_linear_div_sqrt_quadratic hQ h1 h2
    have hor : Real.artanh (env "c" * t * (Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2))⁻¹) ≠ 0 ∨
        0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hA0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t hA
    refine (hP.mul_const _).congr_deriv ?_
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    rw [hjr]
    have hS0 : Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
    generalize Real.artanh (env "c" * t * (Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2))⁻¹) ^ j = R
    field_simp

theorem rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate_holds_real_integer_exponents : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate.conditions rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate.body
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate.result
  exact rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents

theorem rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.conditions rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.body
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.result rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" = env "c" ^ 2 := by
    have h := hc (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hW : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hd, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hj1 : j ≠ -1 := by
    intro h; apply hm1; rw [hm, h]; norm_num
  have ep1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.body →
      (j < 0 → env "d" * w ≠ 0) ∧ 0 < env "a" + env "c" ^ 2 * w ^ 2 ∧
        (-1 < env "c" * w * (Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2))⁻¹ ∧
          env "c" * w * (Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2))⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb] at h
    have hs : Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2) ≠ 0 := by tauto
    refine ⟨?_, Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)), ?_⟩
    · simp only [ne_eq, mul_eq_zero, not_or]; tauto
    · tauto
  obtain ⟨hd0, hQ, h1, h2⟩ := hD t hF.self_of_nhds
  have hj1' : j + 1 < 0 → j < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hdw, hQw, -⟩ := hD w hw
    have hdw' : j + 1 < 0 → env "d" * w ≠ 0 := fun h => hdw (hj1' h)
    simp only [ne_eq, mul_eq_zero, not_or] at hdw'
    simp [Defined, eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hQw.le, (Real.sqrt_pos.mpr hQw).ne']
    tauto
  · filter_upwards [hF] with w hw
    obtain ⟨hdw, hQw, hw1, hw2⟩ := hD w hw
    have hdw' : j + 1 < 0 → env "d" * w ≠ 0 := fun h => hdw (hj1' h)
    simp only [ne_eq, mul_eq_zero, not_or] at hdw'
    simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hd, hm1,
      hQw.le, (Real.sqrt_pos.mpr hQw).ne', hw1, hw2]
    tauto
  · simp only [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ (j + 1) *
        (Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.result) =
        fun w => (env "d" * w) ^ (j + 1) *
            Real.artanh (env "c" * w * (Real.sqrt (env "a" + env "c" ^ 2 * w ^ 2))⁻¹) *
            (env "d" * (env "m" + 1))⁻¹ +
          -env "c" * (env "d" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.body =
        (env "d" * t) ^ j *
          Real.artanh (env "c" * t * (Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2))⁻¹) := by
      simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb]
    rw [hfun, hEF]
    have hA := Section07_03_07.hasDerivAt_artanh_linear_div_sqrt_quadratic hQ h1 h2
    have hor : env "d" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hd0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t ((hasDerivAt_id' t).const_mul (env "d"))
    refine (((hP.mul hA).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    rw [hjr]
    have hS0 : Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
    generalize Real.artanh (env "c" * t * (Real.sqrt (env "a" + env "c" ^ 2 * t ^ 2))⁻¹) = A
    generalize (env "d" * t) ^ j = R
    generalize (env "d" * t) ^ (j + 1) = R1
    field_simp
    ring

theorem rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate_holds_real_integer_exponents : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate.conditions rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate.body
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate.result rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate.integrals
  exact rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.7 #1: rewriting as another integral. -/
theorem rubi07_03_07Rule001ArctanhOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule001ArctanhOfBinomialReduction.conditions
      rubi07_03_07Rule001ArctanhOfBinomialReduction.body rubi07_03_07Rule001ArctanhOfBinomialReduction.result
      rubi07_03_07Rule001ArctanhOfBinomialReduction.integrals := by
  intro env _ t hF
  simp [rubi07_03_07Rule001ArctanhOfBinomialReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -a ^ 2 + -(2 * a * b * P.pow x (n)) + -(b ^ 2 * P.pow x (2 * n)) =
    0 ∨ P.powDefined (1 + (-a ^ 2) + (-(2 * a * b * P.pow x n)) + (-(b ^ 2 * P.pow x (2 * n))))
    (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    have hbaw := al.ne_zero _ _ hba
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n)
    (ic.hasDerivAt_arctanh _ hbb.self_of_nhds) (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv
    ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize I.fn UnaryOperation.arctanh (a + b * P.pow t n) = z1 at *
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : 1 + (-(a + b * W2) ^ 2) = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi07_03_07Rule001ArctanhOfBinomialReduction_holds_real : rubi07_03_07Rule001ArctanhOfBinomialReduction.HoldsForAllExponents .real :=
  rubi07_03_07Rule001ArctanhOfBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_07Rule001ArctanhOfBinomialReduction_holds_complex : rubi07_03_07Rule001ArctanhOfBinomialReduction.HoldsForAllExponents .complex :=
  rubi07_03_07Rule001ArctanhOfBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

/-- 7.3.7 #3: splitting into two integrals. -/
theorem rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.conditions
      rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.body rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.result
      rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.integrals := by
  intro env _ t hF
  simp [rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hla : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + a + b * P.pow x n) := hbb.mono fun x h => by
    have h := (iv.arctanh_ln _ h).1
    rwa [show 1 + (a + b * P.pow x n) = 1 + a + b * P.pow x n by ring] at h
  have hlb : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -a + -(b * P.pow x n)) := hbb.mono fun x h => by
    have h := (iv.arctanh_ln _ h).2.1
    rwa [show 1 + -(a + b * P.pow x n) = 1 + -a + -(b * P.pow x n) by ring] at h
  have hlc := (iv.arctanh_ln _ hbb.self_of_nhds).2.2
  have hld : 1 + (a + b * P.pow t n) = 1 + a + b * P.pow t n := by ring
  have hle : 1 + -(a + b * P.pow t n) = 1 + -a + -(b * P.pow t n) := by ring
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  rw [hlc, hld, hle]
  ring

theorem rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion_holds_real : rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.HoldsForAllExponents .real :=
  rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real InverseFunctionValueLaws.real

theorem rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion_holds_complex : rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion.HoldsForAllExponents .complex :=
  rubi07_03_07Rule003ArctanhOfBinomialOverXExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex

/-- 7.3.7 #7: splitting into two integrals. -/
theorem rubi07_03_07Rule007ArctanhOfLinearInExpExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.conditions
      rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.body rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.result
      rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.integrals := by
  intro env _ t hF
  simp [rubi07_03_07Rule007ArctanhOfLinearInExpExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow f (c + d * x)) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow f (c + d * x)) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hla : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + a + b * P.pow f (c + d * x)) := hbb.mono fun x h => by
    have h := (iv.arctanh_ln _ h).1
    rwa [show 1 + (a + b * P.pow f (c + d * x)) = 1 + a + b * P.pow f (c + d * x) by ring] at h
  have hlb : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -a + -(b * P.pow f (c + d * x))) := hbb.mono fun x h =>
    by
    have h := (iv.arctanh_ln _ h).2.1
    rwa [show 1 + -(a + b * P.pow f (c + d * x)) = 1 + -a + -(b * P.pow f (c + d * x)) by ring] at h
  have hlc := (iv.arctanh_ln _ hbb.self_of_nhds).2.2
  have hld : 1 + (a + b * P.pow f (c + d * t)) = 1 + a + b * P.pow f (c + d * t) := by ring
  have hle : 1 + -(a + b * P.pow f (c + d * t)) = 1 + -a + -(b * P.pow f (c + d * t)) := by ring
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  rw [hlc, hld, hle]

theorem rubi07_03_07Rule007ArctanhOfLinearInExpExpansion_holds_real : rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.HoldsForAllExponents .real :=
  rubi07_03_07Rule007ArctanhOfLinearInExpExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real InverseFunctionValueLaws.real

theorem rubi07_03_07Rule007ArctanhOfLinearInExpExpansion_holds_complex : rubi07_03_07Rule007ArctanhOfLinearInExpExpansion.HoldsForAllExponents .complex :=
  rubi07_03_07Rule007ArctanhOfLinearInExpExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex

/-- 7.3.7 #9: splitting into two integrals. -/
theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.conditions
      rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.body rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.result
      rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow f (c + d * x)) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow f (c + d * x)) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hla : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + a + b * P.pow f (c + d * x)) := hbc.mono fun x h => by
    have h := (iv.arctanh_ln _ h).1
    rwa [show 1 + (a + b * P.pow f (c + d * x)) = 1 + a + b * P.pow f (c + d * x) by ring] at h
  have hlb : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -a + -(b * P.pow f (c + d * x))) := hbc.mono fun x h =>
    by
    have h := (iv.arctanh_ln _ h).2.1
    rwa [show 1 + -(a + b * P.pow f (c + d * x)) = 1 + -a + -(b * P.pow f (c + d * x)) by ring] at h
  have hlc := (iv.arctanh_ln _ hbc.self_of_nhds).2.2
  have hld : 1 + (a + b * P.pow f (c + d * t)) = 1 + a + b * P.pow f (c + d * t) := by ring
  have hle : 1 + -(a + b * P.pow f (c + d * t)) = 1 + -a + -(b * P.pow f (c + d * t)) := by ring
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  rw [hlc, hld, hle]
  ring

theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion_holds_real : rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.HoldsForAllExponents .real :=
  rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real InverseFunctionValueLaws.real StrictOrderLaws.real

theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion_holds_complex : rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.HoldsForAllExponents .complex :=
  rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex StrictOrderLaws.complex

/-- 7.3.7 #23: rewriting as another integral. -/
theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions
      rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.result
      rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨he1, he2⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne_zero_of_root_ne_zero hbe.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => a + c ^ 2 * v ^ 2) (ic.root _ hba.self_of_nhds hbbu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + e * v ^ 2) (ic.root _ hbe.self_of_nhds hbfu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbf0)).fun_mul
    h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbci h1
  generalize P.pow (I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) m = W1 at *
  generalize I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.root (d + e * t ^ 2) 2 = z3 at *
  have hfa1 : 1 + (-(c * t * z2⁻¹) ^ 2) = 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) = zW at *
  field_simp
  grind

theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_real : rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real :=
  rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_complex : rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.HoldsForAllExponents .complex :=
  rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.3.7 #21: closed form. -/
theorem rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions
      rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.body rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.arctanh
    (c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)) (m + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.arctanh
    (c * v * (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c * v * (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹)
    (ic.hasDerivAt_arctanh _ hbc.self_of_nhds) (((hasDerivAt_id' t).const_mul _).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => a + c ^ 2 * v ^ 2) (ic.root _ hba.self_of_nhds hbfu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbb0)))).mul_const
    _).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) (m + 1) = P.pow
    (I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) m *
    (I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbci hd1 hp1
  generalize P.pow (I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) (m + 1) = W1 at *
  generalize P.pow (I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)) m = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  have hfa1 : 1 + (-(c * t * z2⁻¹) ^ 2) = 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) = zW at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_complex : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.3.7 #17: raising `m` by 1. -/
theorem rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.conditions
      rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.body rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.result
      rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  subst he1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹) ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbcu0 := ic.radicand_ne_zero_of_root_ne_zero hbb.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds)
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => c * v *
    (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹) (ic.hasDerivAt_arctanh _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_mul ((hasDerivAt_fun_comp (f := fun v => a + c ^ 2 * v ^ 2)
    (ic.root _ hbb.self_of_nhds hbcu0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv hbc0)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbdi hd1 h1 hp1
  generalize I.fn UnaryOperation.arctanh (c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) m = W2 at *
  have hfa1 : 1 + (-(c * t * z2⁻¹) ^ 2) = 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-((c * t) ^ 2 * z2⁻¹ ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_complex : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.3.7 #2: rewriting as another integral. -/
theorem rubi07_03_07Rule002ArccothOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule002ArccothOfBinomialReduction.conditions
      rubi07_03_07Rule002ArccothOfBinomialReduction.body rubi07_03_07Rule002ArccothOfBinomialReduction.result
      rubi07_03_07Rule002ArccothOfBinomialReduction.integrals := by
  intro env _ t hF
  simp [rubi07_03_07Rule002ArccothOfBinomialReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -a ^ 2 + -(2 * a * b * P.pow x (n)) + -(b ^ 2 * P.pow x (2 * n)) =
    0 ∨ P.powDefined (1 + (-a ^ 2) + (-(2 * a * b * P.pow x n)) + (-(b ^ 2 * P.pow x (2 * n))))
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have hbaw := al.ne_zero _ _ hba
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => (a + b * P.pow v n)⁻¹)
    (ic.hasDerivAt_arctanh _ hbc.self_of_nhds) ((((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _).fun_inv hbb0))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize I.fn UnaryOperation.arctanh ((a + b * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(a + b * W2)⁻¹ ^ 2) = (1 + (-(a + b * W2) ^ 2)) * (-((a + b * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(a + b * W2) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(a + b * W2) ^ 2) = zW at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi07_03_07Rule002ArccothOfBinomialReduction_holds_real : rubi07_03_07Rule002ArccothOfBinomialReduction.HoldsForAllExponents .real :=
  rubi07_03_07Rule002ArccothOfBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_07Rule002ArccothOfBinomialReduction_holds_complex : rubi07_03_07Rule002ArccothOfBinomialReduction.HoldsForAllExponents .complex :=
  rubi07_03_07Rule002ArccothOfBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

/-- 7.3.7 #4: splitting into two integrals. -/
theorem rubi07_03_07Rule004ArccothOfBinomialOverXExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.conditions
      rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.body rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.result
      rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.integrals := by
  intro env _ t hF
  simp [rubi07_03_07Rule004ArccothOfBinomialOverXExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hla : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + (a + b * P.pow x n)⁻¹) := hbc.mono fun x h => by
    have h := (iv.arctanh_ln _ h).1
    rwa [show 1 + ((a + b * P.pow x n)⁻¹) = 1 + (a + b * P.pow x n)⁻¹ by ring] at h
  have hlb : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a + b * P.pow x n)⁻¹) := hbc.mono fun x h => by
    have h := (iv.arctanh_ln _ h).2.1
    rwa [show 1 + -((a + b * P.pow x n)⁻¹) = 1 + -(a + b * P.pow x n)⁻¹ by ring] at h
  have hlc := (iv.arctanh_ln _ hbc.self_of_nhds).2.2
  have hld : 1 + ((a + b * P.pow t n)⁻¹) = 1 + (a + b * P.pow t n)⁻¹ := by ring
  have hle : 1 + -((a + b * P.pow t n)⁻¹) = 1 + -(a + b * P.pow t n)⁻¹ := by ring
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  rw [hlc, hld, hle]
  ring

theorem rubi07_03_07Rule004ArccothOfBinomialOverXExpansion_holds_real : rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.HoldsForAllExponents
  .real :=
  rubi07_03_07Rule004ArccothOfBinomialOverXExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real
    InverseFunctionValueLaws.real

theorem rubi07_03_07Rule004ArccothOfBinomialOverXExpansion_holds_complex : rubi07_03_07Rule004ArccothOfBinomialOverXExpansion.HoldsForAllExponents
  .complex :=
  rubi07_03_07Rule004ArccothOfBinomialOverXExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    InverseFunctionDerivativeLaws.complex InverseFunctionValueLaws.complex

/-- 7.3.7 #12: rewriting as another integral. -/
theorem rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.conditions
      rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.body rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.result
      rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.integrals := by
  intro env _ t hF
  simp [rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : (c * (a + b * P.pow x (n))⁻¹)⁻¹ = (a * (c)⁻¹ + b * P.pow x (n) * (c)⁻¹) := by
    rw [mul_inv, inv_inv]; ring
  simp only [hr1] at hF ⊢
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * c⁻¹ + b * P.pow x n * c⁻¹) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a * c⁻¹ + b * P.pow x n * c⁻¹) ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rfl

theorem rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_real : rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.HoldsForAllExponents .real :=
  rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_complex : rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.HoldsForAllExponents .complex :=
  rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.3.7 #24: rewriting as another integral. -/
theorem rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.conditions
      rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.body rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.result
      rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩, hbf, hbg⟩ := hF
  obtain ⟨he1, he2⟩ := hcs
  subst he1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹ ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  obtain ⟨⟨hbca0, hbcb0⟩, hbcc0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf2 := ic.root_sq _ hbf.self_of_nhds
  have hbgu0 := ic.radicand_ne_zero_of_root_ne_zero hbf.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds)
  have hbg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => a + c ^ 2 * v ^ 2) (ic.root _ hba.self_of_nhds hbbu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + e * v ^ 2) (ic.root _ hbf.self_of_nhds hbgu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbg0)).fun_mul
    h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbg hbdi h1
  generalize P.pow (I.fn UnaryOperation.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹)) m = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.root (d + e * t ^ 2) 2 = z3 at *
  have hbcc_z2 : z2 ≠ 0 := by
    rintro rfl
    simp at hbcc0
  generalize hz11 : 1 + (-(c * t * z2⁻¹)⁻¹ ^ 2) = z11 at *
  field_simp
  subst hz11
  grind

theorem rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_real : rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real :=
  rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_complex : rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.HoldsForAllExponents .complex :=
  rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.3.7 #22: closed form. -/
theorem rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.conditions
      rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.body rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.result := by
  intro env hcs t hF
  simp [rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign, rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩, hbf, hbg⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹ ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  obtain ⟨⟨hbca0, hbcb0⟩, hbcc0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf2 := ic.root_sq _ hbf.self_of_nhds
  have hbgu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds)
  have hbg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.arctanh
    ((c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹)) (m + 1) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.arctanh
    ((c * v * (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹)⁻¹)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => (c * v * (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹)⁻¹)
    (ic.hasDerivAt_arctanh _ hbd.self_of_nhds) ((((hasDerivAt_id' t).const_mul _).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => a + c ^ 2 * v ^ 2) (ic.root _ hba.self_of_nhds hbgu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbb0)).fun_inv
    (by grind)))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹)) (m + 1) =
    P.pow (I.fn UnaryOperation.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹)) m *
    (I.fn UnaryOperation.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbe0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbg hbdi hd1 hp1
  generalize P.pow (I.fn UnaryOperation.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹)) (m + 1) = W1
    at *
  generalize P.pow (I.fn UnaryOperation.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹)) m = W2 at *
  generalize I.fn UnaryOperation.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  have hbcc_z2 : z2 ≠ 0 := by
    rintro rfl
    simp at hbcc0
  generalize hz11 : 1 + (-(c * t * z2⁻¹)⁻¹ ^ 2) = z11 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz11
  grind

theorem rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign_holds_real : rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.HoldsForAllExponents
  .real :=
  rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign_holds_complex : rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign.HoldsForAllExponents
  .complex :=
  rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- rubi734r5Misc: rewriting as another integral. -/
theorem rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction.conditions
      rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction.body rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction.result
      rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨-, -, hn1, hn2⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -a ^ 2 + -(2 * a * b * P.pow x (n)) + -(b ^ 2 * P.pow x (2 * n)) =
    0 ∨ P.powDefined (1 + (-a ^ 2) + (-(2 * a * b * P.pow x n)) + (-(b ^ 2 * P.pow x (2 * n))))
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have hbbw := al.ne_zero _ _ hbb
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp2 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbci hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.fn UnaryOperation.arctanh (a + b * P.pow t n) = z1 at *
  generalize P.pow t (m + 1) = W1 at *
  generalize P.pow t (m + n) = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz4 : 1 + (-(a + b * W5) ^ 2) = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction_holds_real : rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction.HoldsForAllExponents .real :=
  rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction_holds_complex : rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction.HoldsForAllExponents .complex :=
  rubi07_03_07Rule005XPowerTimesArctanhOfBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

/-- 7.3.4 #6: rewriting as another integral. -/
theorem rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction.conditions
      rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction.body rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction.result
      rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨-, -, hn1, hn2⟩ := hcs
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -a ^ 2 + -(2 * a * b * P.pow x (n)) + -(b ^ 2 * P.pow x (2 * n)) =
    0 ∨ P.powDefined (1 + (-a ^ 2) + (-(2 * a * b * P.pow x n)) + (-(b ^ 2 * P.pow x (2 * n))))
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbdi] with x hba hbb hbc hbd hbdi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi
    have hbbw := al.ne_zero _ _ hbb
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => (a + b * P.pow v n)⁻¹) (ic.hasDerivAt_arctanh _ hbd.self_of_nhds)
    ((((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _).fun_inv hbc0))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp2 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbdi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.fn UnaryOperation.arctanh ((a + b * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (m + 1) = W1 at *
  generalize P.pow t (m + n) = W2 at *
  generalize P.pow t (2 * n) = W3 at *
  generalize P.pow t m = W4 at *
  generalize P.pow t n = W5 at *
  have hfa1 : 1 + (-(a + b * W5)⁻¹ ^ 2) = (1 + (-(a + b * W5) ^ 2)) * (-((a + b * W5) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(a + b * W5) ^ 2) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(a + b * W5) ^ 2) = zW at *
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction_holds_real : rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction.HoldsForAllExponents .real :=
  rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction_holds_complex : rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction.HoldsForAllExponents .complex :=
  rubi07_03_07Rule006XPowerTimesArccothOfBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

/-- 7.3.4 #18: raising `m` by 1. -/
theorem rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.conditions
      rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.body rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.result
      rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hbei : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹ ^ 2) = 0 ∨
    P.powDefined (1 + (-(c * x * (I.root (a + c ^ 2 * x ^ 2) 2)⁻¹)⁻¹ ^ 2)) (-1) :=
    hbe.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbcu0 := ic.radicand_ne_zero_of_root_ne_zero hbb.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds)
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  obtain ⟨⟨hbda0, hbdb0⟩, hbdc0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbei0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbei.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v =>
    (c * v * (I.root (a + c ^ 2 * v ^ 2) 2)⁻¹)⁻¹) (ic.hasDerivAt_arctanh _ hbe.self_of_nhds)
    ((((hasDerivAt_id' t).const_mul _).fun_mul ((hasDerivAt_fun_comp (f := fun v => a + c ^ 2 * v ^ 2)
    (ic.root _ hbb.self_of_nhds hbcu0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv hbc0)).fun_inv (by grind)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbei hd1 h1 hp1
  generalize I.fn UnaryOperation.arctanh ((c * t * (I.root (a + c ^ 2 * t ^ 2) 2)⁻¹)⁻¹) = z1 at *
  generalize I.root (a + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) m = W2 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbdc_z2 : z2 ≠ 0 := by
    rintro rfl
    simp at hbdc0
  generalize hz9 : 1 + (-(c * t * z2⁻¹)⁻¹ ^ 2) = z9 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz9
  grind

theorem rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_real : rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.HoldsForAllExponents .real :=
  rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_complex : rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.HoldsForAllExponents .complex :=
  rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04_holds_complex : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04, rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04_holds_real : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04, rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04_holds_real_integer_exponents : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04, rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04_holds_complex : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04, rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04_holds_real : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04, rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04_holds_real_integer_exponents : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04, rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy_holds_complex : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy, rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy_holds_real : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy, rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy_holds_real_integer_exponents : rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy, rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule017XPowerTimesArctanhOfQuotientOfXBySqrtQuadraticBinomialReductionCopyFrom07_03_04Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_complex : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_real : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "b") (.pow (.var "c") (.int 2))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_07Rule021PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCopyFrom07_03_04Nondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting.conditions rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting.body rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting.result rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = variableC, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => H7 (by linear_combination h)
  have ha1 : (a * variableC⁻¹ + b * P.pow x n * variableC⁻¹)⁻¹ = variableC * (a + b * P.pow x n)⁻¹ := by field_simp
  simp only [ha1]
  have hn2 : a * variableC⁻¹ + b * P.pow x n * variableC⁻¹ ≠ 0 := by
    rw [show a * variableC⁻¹ + b * P.pow x n * variableC⁻¹ = ((P.pow x n
        * b + a)) / (variableC) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (H2)
  exact ⟨⟨⟨⟨⟨H2, H6, H2⟩, hn2⟩, H8⟩, H9⟩, trivial⟩

theorem rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting_holds_real : rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting.HoldsForAllExponents .real := rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting_holds_complex : rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting.HoldsForAllExponents .complex := rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
