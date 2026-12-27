module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules013To024OfArctanhOrArccothOfQuotientOfXBySqrtQuadraticBinomial
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_03_07.RuleLemmas
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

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

theorem rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_complex : rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule018XPowerTimesArccothOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

end OSR.Rubi
