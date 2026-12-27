module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules013To024OfArctanhOrArccothOfQuotientOfXBySqrtQuadraticBinomial
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolicTangent

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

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
  .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule022PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormCorrectedSign_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

end OSR.Rubi
