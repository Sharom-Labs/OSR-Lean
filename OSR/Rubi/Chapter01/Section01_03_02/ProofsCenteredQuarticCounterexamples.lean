module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.StatedRules010To018
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_03_02.ProofsCenteredQuarticReal
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section
noncomputable section

/-! # Domain failures of the printed centered-quartic primitives -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem centered_refute {K : Type} [NontriviallyNormedField K] {I : FieldInterpretation K}
    {P : PowerExtension I} (L : PowerDerivativeLaws I P) (general positive : Bool) (v : String → K) (t : K)
    (hc : ∀ c ∈ (centeredQuarticRule general positive).conditions, ConditionHoldsWithPowers I P v c)
    (hP : centeredQuarticDenom v t ≠ 0)
    (hn : ¬ DefinedWithPowers I P (Function.update v "x" t) (centeredQuarticRule general positive).result) :
    ¬ AntiderivativeHoldsForAllExponents I P "x" (centeredQuarticRule general positive).conditions
      (centeredQuarticRule general positive).body (centeredQuarticRule general positive).result := by
  apply not_antiderivativeHoldsForAllExponents_of_result_not_defined v t hc _ hn
  have h : ∀ᶠ x in 𝓝 t, centeredQuarticDenom v x ≠ 0 := (show ContinuousAt (centeredQuarticDenom v) t by unfold centeredQuarticDenom; fun_prop)
    (isOpen_ne.mem_nhds hP)
  exact h.mono fun x hx => (centered_quartic_read_body _ L general positive v x).1.mpr hx

private theorem centered_real_positive_refute (general : Bool) :
    ¬ (centeredQuarticRule general true).HoldsOffAllCuts .real := by
  let v : String → ℝ := centeredQuarticSample general true
  let t : ℝ := if general then 0 else 1
  have hh := centered_refute PowerDerivativeLaws.real general true v t
  cases general <;> apply hh
  all_goals try solve | norm_num [centeredQuarticDenom, centeredQuarticSample, v, t]
  all_goals try solve | norm_num [centeredQuarticRule, rubi01_03_02Rule010QuadraticOverQuarticClosedForm,
        rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm, centeredQuarticSample, v,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_two]
  all_goals
    intro h
    have hn := h.1.2.2
    norm_num [evalWithPowers, FieldInterpretation.real, PowerExtension.real, Function.update,
      centeredQuarticSample, v, t, Real.rpow_two, show Real.sqrt 4 = 2 by norm_num] at hn

/-- At `(A,B,C,a,b,c,d,e)=(3,2,1,-1,-2,8,6,1)` and `x=0`, the first real `arctanh` has argument `2`. -/
theorem rubi01_03_02Rule010QuadraticOverQuarticClosedForm_not_holds_real :
    ¬ rubi01_03_02Rule010QuadraticOverQuarticClosedForm.HoldsForAllExponents .real := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real <|
  centered_real_positive_refute true

/-- At `(A,C,a,b,c,d,e)=(2,1,4,-4,-4,2,1)` and `x=1`, the first real `arctanh` has argument `2`. -/
theorem rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm_not_holds_real :
    ¬ rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm.HoldsForAllExponents .real := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real <|
  centered_real_positive_refute false

/-- At `(A,B,C,a,b,c,d,e)=(1,2,1,2,6,7,4,1)`, `x=0`, the printed `B²-4AC` denominator vanishes. -/
theorem rubi01_03_02Rule012QuadraticOverQuarticClosedForm_not_holds_real :
    ¬ rubi01_03_02Rule012QuadraticOverQuarticClosedForm.HoldsForAllExponents .real := by
  apply centered_refute PowerDerivativeLaws.real true false centeredQuarticDoubleRootSample 0
  · norm_num [centeredQuarticRule, rubi01_03_02Rule012QuadraticOverQuarticClosedForm, centeredQuarticDoubleRootSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_two]
  · norm_num [centeredQuarticDenom, centeredQuarticDoubleRootSample]
  · intro h
    have hn := h.2.2.1.2.2
    norm_num [evalWithPowers, FieldInterpretation.real, PowerExtension.real, Function.update,
      centeredQuarticDoubleRootSample, Real.rpow_two] at hn

private theorem centered_complex_refute (general positive : Bool) :
    ¬ (centeredQuarticRule general positive).HoldsOffAllCuts .complex := by
  let v : String → ℂ := centeredQuarticSample general positive
  let t : ℂ := (if positive then 1 else -1 + 2 * Complex.I) - (if general then 1 else 0)
  have hs : ComplexFunctions.sqrt (4 : ℂ) = 2 := by rw [complex_sqrt_four]; norm_num
  have hh := centered_refute PowerDerivativeLaws.complex general positive v t
  cases general <;> cases positive <;> apply hh
  all_goals try solve
    | have h : (centeredQuarticDenom v t).re ≠ 0 := by
        norm_num [centeredQuarticDenom, centeredQuarticSample, v, t, pow_succ,
          Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.mul_im]
      exact fun hn => h (by rw [hn]; simp)
  all_goals try solve | norm_num [centeredQuarticRule, rubi01_03_02Rule010QuadraticOverQuarticClosedForm,
        rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm, rubi01_03_02Rule012QuadraticOverQuarticClosedForm,
        rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm, centeredQuarticSample, v,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_ofNat]
  all_goals
    intro h
    first | have hn := h.1.2.2.2 | have hn := h.1.2.2
    norm_num [evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Function.update, centeredQuarticSample,
      v, t, hs, Complex.cpow_ofNat, Complex.cpow_neg, Complex.cpow_one, Complex.mem_slitPlane_iff, pow_succ,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.mul_im] at hn

/-- The same sample as over ℝ puts `1-2` on the principal `arctanh` cut. -/
theorem rubi01_03_02Rule010QuadraticOverQuarticClosedForm_not_holds_off_all_cuts :
    ¬ rubi01_03_02Rule010QuadraticOverQuarticClosedForm.HoldsOffAllCuts .complex :=
  centered_complex_refute true true

/-- The same sample as over ℝ puts `1-2` on the principal `arctanh` cut. -/
theorem rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm_not_holds_off_all_cuts :
    ¬ rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm.HoldsOffAllCuts .complex :=
  centered_complex_refute false true

/-- At `(A,B,C,a,b,c,d,e)=(3,2,1,1,2,10,6,1)`, `x=-2+2i`, the first `arctan` argument is `2i`. -/
theorem rubi01_03_02Rule012QuadraticOverQuarticClosedForm_not_holds_off_all_cuts :
    ¬ rubi01_03_02Rule012QuadraticOverQuarticClosedForm.HoldsOffAllCuts .complex :=
  centered_complex_refute true false

/-- At `(A,C,a,b,c,d,e)=(2,1,4,-4,-2,2,1)`, `x=-1+2i`, the first `arctan` argument is `2i`. -/
theorem rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm_not_holds_off_all_cuts :
    ¬ rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm.HoldsOffAllCuts .complex :=
  centered_complex_refute false false

private theorem centered_principal_refute (general positive : Bool) :
    ¬ (centeredQuarticRule general positive).HoldsForAllExponents .complex := by
  let v : String → ℂ := centeredQuarticSample general positive
  let t : ℂ := (if positive then 1 else -1 + 2 * Complex.I) - (if general then 1 else 0)
  have hs : ComplexFunctions.sqrt (4 : ℂ) = 2 := by rw [complex_sqrt_four]; norm_num
  intro h
  have hK : (centeredQuarticRule general positive).ConstantsAreOffCuts .none v := by
    cases general <;> cases positive <;>
      constants_off_cuts [centeredQuarticRule, rubi01_03_02Rule010QuadraticOverQuarticClosedForm,
        rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm, rubi01_03_02Rule012QuadraticOverQuarticClosedForm,
        rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm, centeredQuarticSample, v, Complex.cpow_two, hs]
  have hh : centeredQuarticDenom v t ≠ 0 →
      (∀ c ∈ (centeredQuarticRule general positive).conditions,
        ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex v c) →
      (¬ DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
        (Function.update v "x" t) (centeredQuarticRule general positive).result) → False := by
    intro hP hc hn
    have hNear : ∀ᶠ x in 𝓝 t, centeredQuarticDenom v x ≠ 0 :=
      (show ContinuousAt (centeredQuarticDenom v) t by unfold centeredQuarticDenom; fun_prop)
        (isOpen_ne.mem_nhds hP)
    have hF := hNear.mono fun x hx =>
      (centered_quartic_read_body _ PowerDerivativeLaws.complex general positive v x).1.mpr hx
    have hshape : (centeredQuarticRule general positive).shape = .antideriv := by
      cases general <;> cases positive <;> rfl
    have hx : (centeredQuarticRule general positive).x = "x" := by
      cases general <;> cases positive <;> rfl
    have hA := antiderivative_of_constants_off_cuts (E := .none) hshape h hK
    rw [hx] at hA
    exact hn (hA hc t hF).1.self_of_nhds
  cases general <;> cases positive <;> apply hh
  all_goals try solve
    | have h : (centeredQuarticDenom v t).re ≠ 0 := by
        norm_num [centeredQuarticDenom, centeredQuarticSample, v, t, pow_succ,
          Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.mul_im]
      exact fun hn => h (by rw [hn]; simp)
  all_goals try solve | norm_num [centeredQuarticRule, rubi01_03_02Rule010QuadraticOverQuarticClosedForm,
        rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm, rubi01_03_02Rule012QuadraticOverQuarticClosedForm,
        rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm, centeredQuarticSample, v,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_ofNat]
  all_goals
    intro h
    first | have hn := h.1.2.2.2 | have hn := h.1.2.2
    norm_num [evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Function.update, centeredQuarticSample,
      v, t, hs, Complex.cpow_ofNat, Complex.cpow_neg, Complex.cpow_one, Complex.mem_slitPlane_iff, pow_succ,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.mul_im] at hn

/-- The same sample as over ℝ puts `1-2` on the principal `arctanh` cut. -/
theorem rubi01_03_02Rule010QuadraticOverQuarticClosedForm_not_holds_complex :
    ¬ rubi01_03_02Rule010QuadraticOverQuarticClosedForm.HoldsForAllExponents .complex :=
  centered_principal_refute true true

/-- The same sample as over ℝ puts `1-2` on the principal `arctanh` cut. -/
theorem rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm_not_holds_complex :
    ¬ rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm.HoldsForAllExponents .complex :=
  centered_principal_refute false true

/-- At `(A,B,C,a,b,c,d,e)=(3,2,1,1,2,10,6,1)`, `x=-2+2i`, the first `arctan` argument is `2i`. -/
theorem rubi01_03_02Rule012QuadraticOverQuarticClosedForm_not_holds_complex :
    ¬ rubi01_03_02Rule012QuadraticOverQuarticClosedForm.HoldsForAllExponents .complex :=
  centered_principal_refute true false

/-- At `(A,C,a,b,c,d,e)=(2,1,4,-4,-2,2,1)`, `x=-1+2i`, the first `arctan` argument is `2i`. -/
theorem rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm_not_holds_complex :
    ¬ rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm.HoldsForAllExponents .complex :=
  centered_principal_refute false false

end OSR.Rubi
