module

public import OSR.Rubi.Chapter01.Section01_03_02.ProofsPalindromicQuarticComplex
public import OSR.Rubi.Chapter01.Section01_03_02.ProofsPalindromicQuarticReal -- shake: keep (the layout also finds the real proofs here)
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Admissible samples for the complex palindromic quartic charts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "𝕀" E => FieldInterpretation.complex.withHeadInterpretation E
local notation "𝕡" E => PowerExtension.complexWithHeads E

def palindromicChartSign (negative : Bool) : ℤ := if negative then -1 else 1

private def palindromicComplexSample (positive square negative : Bool) (s : String) : ℂ :=
  if s = "b" ∨ s = "e" then
    if square then (if positive then 2 * Complex.I else 3)
    else (if negative then 1 else 4) * (if positive then Complex.I else 1)
  else if s = "c" then (if positive then 1 else if square then 17 / 4 else 3)
  else if s = "g" then -1 else 1

private def palindromicComplexPoint (positive square negative : Bool) : ℂ :=
  if square && negative then (if positive then Complex.I / 2 else -1) else 0

theorem pal_complex_applies (E : HeadInterpretation ℂ) (positive square negative : Bool) (suffix : String) :
    let r := palindromicComplexVariant positive square (palindromicChartSign negative) suffix
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x) (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  let v := palindromicComplexSample positive square negative
  let t := palindromicComplexPoint positive square negative
  let σ := palindromicChartSign negative
  let a := v "a"; let b := v "b"; let k := palindromicK v
  have hc : ∀ c ∈ (palindromicComplexVariant positive square σ suffix).conditions,
      ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c := by
    intro c hc
    rw [show (palindromicComplexVariant positive square σ suffix).conditions =
      (palindromicRule positive).conditions ++ [palindromicDeltaCondition square] by rfl] at hc
    rcases List.mem_append.1 hc with hm | hm
    · cases positive <;> cases square <;> cases negative <;>
        simp [palindromicRule, rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm,
          rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm] at hm <;>
        (repeat' rcases hm with hm | hm) <;>
        norm_num [v, palindromicComplexSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
          Complex.cpow_ofNat, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.div_im,
          Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.div_re, Complex.normSq]
    · obtain rfl := List.mem_singleton.1 hm
      rw [palindromic_delta_condition _ (PowerDerivativeLaws.complexWithHeads E) square v]
      cases positive <;> cases square <;> cases negative <;>
        norm_num [v, palindromicComplexSample, palindromicK, palindromicDelta, mul_pow, Complex.I_sq]
  obtain ⟨ha, hb, hd, _, he, hg, hD, hR, hk, hΔ⟩ := pal_complex_read E positive square σ suffix v hc
  have hpv : palindromicP a b k t = if square && negative then (if positive then 1/16 else 1/4) else 1 := by
    cases positive <;> cases square <;> cases negative <;>
      norm_num [a, b, k, t, v, palindromicComplexSample, palindromicComplexPoint, palindromicK, palindromicP,
        palindromicQ, div_pow, Complex.I_sq]; ring_nf; norm_num [Complex.I_sq]
  have hp : palindromicP a b k t ∈ Complex.slitPlane := by
    rw [hpv]
    cases positive <;> cases square <;> cases negative <;>
      apply Or.inl <;> norm_num [Complex.div_re, Complex.normSq]
  have HQ : palindromicQ a b t = if square && negative then (if positive then -1/4 else -1) else 1 := by
    cases positive <;> cases square <;> cases negative <;>
      norm_num [a, b, t, v, palindromicComplexSample, palindromicComplexPoint, palindromicQ, div_pow, Complex.I_sq];
      ring_nf; norm_num [Complex.I_sq]
  have HW : palindromicW a b t = if square && negative then (if positive then 1/2 else 1) else 2 := by
    cases positive <;> cases square <;> cases negative <;>
      norm_num [a, b, t, v, palindromicComplexSample, palindromicComplexPoint, palindromicW, div_pow, Complex.I_sq];
      ring_nf; norm_num [Complex.I_sq]
  have hQ : palindromicQ a b t ≠ 0 := by
    rw [HQ]
    cases positive <;> cases square <;> cases negative <;> norm_num
  have hσ : (σ : ℂ) ≠ 0 := by cases negative <;> norm_num [σ, palindromicChartSign]
  have hcut : palComplexCutEval positive square σ v t ∈ Complex.slitPlane := by
    cases square
    · have hRt : palComplexRoot v t = 1 := by
        unfold palComplexRoot
        rw [show palindromicP (v "a") (v "b") (palindromicK v) t = 1 from hpv, complex_sqrt_one]
      have hq : palComplexR positive v = if positive then Complex.I else 1 := by
        cases positive <;> cases negative <;>
          norm_num [palComplexR, palComplexD, palindromicK, v, palindromicComplexSample, complex_sqrt_one]
      change (σ : ℂ) * ((palindromicS a b k (palComplexRoot v) t - palComplexR positive v) /
        (palindromicS a b k (palComplexRoot v) t + palComplexR positive v)) ∈ Complex.slitPlane
      rw [hq, palindromicS, palindromicV, HQ, hRt]
      cases positive <;> cases negative <;> apply Or.inl <;>
        norm_num [σ, palindromicChartSign, a, b, k, v, t, palindromicComplexSample, palindromicComplexPoint,
          Complex.div_re, Complex.normSq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im]
    · change (σ : ℂ) * (palindromicQ a b t / palindromicW a b t) ∈ Complex.slitPlane
      rw [HQ, HW]
      cases positive <;> cases negative <;> apply Or.inl <;>
        norm_num [σ, palindromicChartSign, Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
          Complex.neg_im, Complex.div_im, Complex.normSq]
  obtain ⟨_, _, d, hd', _⟩ := pal_complex_cut_data E positive square σ v t hσ ha hb hD hR hk hΔ hp hQ
  have hn := hd'.continuousAt (Complex.isOpen_slitPlane.mem_nhds hcut)
  have hnP := (hasDerivAt_palindromic_p a b k t).continuousAt (Complex.isOpen_slitPlane.mem_nhds hp)
  have hnQ := (show ContinuousAt (palindromicQ a b) t from by unfold palindromicQ; fun_prop) (isOpen_ne.mem_nhds hQ)
  refine ⟨v, t, hc, ?_⟩
  filter_upwards [hn, hnP, hnQ] with x hx hxP hxQ
  refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨
    (pal_complex_body E positive v x ha hd he hg).mpr ⟨hxP, hxQ⟩, ?_⟩
  simp only [palindromicComplexVariant, List.mem_singleton, forall_eq, pal_complex_cut_eval]
  exact ⟨(pal_complex_cut_data E positive square σ v x hσ ha hb hD hR hk hΔ hxP hxQ).1, hx⟩

private theorem pal_complex_refute (positive : Bool) :
    ¬ (palindromicRule positive).HoldsOffAllCuts .complex := by
  let v := palindromicComplexSample positive false false
  have hRefute : ¬ AntiderivativeHoldsForAllExponents .complex PowerExtension.complex "x"
      (palindromicRule positive).conditions (palindromicRule positive).body (palindromicRule positive).result := by
    apply not_antiderivativeHoldsForAllExponents_of_result_not_defined v 0
    · cases positive <;> norm_num [palindromicRule,
        rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm,
        rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm,
        v, palindromicComplexSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_ofNat]
    · have ha : v "a" ≠ 0 := by norm_num [v, palindromicComplexSample]
      have hd : v "d" ≠ 0 := by norm_num [v, palindromicComplexSample]
      have he : v "e" = v "d" * v "b" / v "a" := by simp [v, palindromicComplexSample]
      have hg : v "g" = -v "f" := by norm_num [v, palindromicComplexSample]
      let a := v "a"; let b := v "b"; let k := palindromicK v
      have hp : palindromicP a b k 0 ∈ Complex.slitPlane := Or.inl (by norm_num [a, v, palindromicComplexSample, palindromicP, palindromicQ])
      have hq : palindromicQ a b 0 ≠ 0 := by norm_num [a, v, palindromicComplexSample, palindromicQ]
      have hnP := (hasDerivAt_palindromic_p a b k 0).continuousAt (Complex.isOpen_slitPlane.mem_nhds hp)
      have hnQ := (show ContinuousAt (palindromicQ a b) 0 from by unfold palindromicQ; fun_prop) (isOpen_ne.mem_nhds hq)
      filter_upwards [hnP, hnQ] with x hxP hxQ
      exact (palindromic_read_body _ PowerDerivativeLaws.complex positive v x ha hd he hg).1.mpr
        ⟨⟨intValue_complex_two, .inl hxP⟩, hxQ, (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hxP)⟩
    · cases positive <;> intro h
      · have hn := h.2.2.2
        norm_num [evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Function.update, v,
          palindromicComplexSample, Complex.cpow_ofNat, Complex.cpow_neg, Complex.cpow_one, complex_sqrt_one,
          Complex.mem_slitPlane_iff] at hn
      · have hn := h.2.2
        norm_num [evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Function.update, v,
          palindromicComplexSample, Complex.cpow_ofNat, Complex.cpow_neg, Complex.cpow_one, complex_sqrt_one,
          Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mem_slitPlane_iff, pow_two] at hn
  cases positive <;> exact hRefute

/-- At `a=c=d=f=1`, `b=e=4i`, `g=-1`, `x=0`, the `arctan` argument is `2i`. -/
theorem rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm_not_holds_off_all_cuts :
    ¬ rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm.HoldsOffAllCuts .complex :=
  pal_complex_refute true

/-- At `a=d=f=1`, `b=e=4`, `c=3`, `g=-1`, `x=0`, the `arctanh` argument is `2`. -/
theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm_not_holds_off_all_cuts :
    ¬ rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm.HoldsOffAllCuts .complex :=
  pal_complex_refute false

private theorem pal_principal_refute (positive : Bool) :
    ¬ (palindromicRule positive).HoldsForAllExponents .complex := by
  let v := palindromicComplexSample positive false false
  intro h
  have hK : (palindromicRule positive).ConstantsAreOffCuts .none v := by
    cases positive <;>
      constants_off_cuts [palindromicRule,
        rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm,
        rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm,
        v, palindromicComplexSample, Complex.cpow_two, complex_sqrt_one]
  have hshape : (palindromicRule positive).shape = .antideriv := by cases positive <;> rfl
  have hx : (palindromicRule positive).x = "x" := by cases positive <;> rfl
  have hA := antiderivative_of_constants_off_cuts (E := .none) hshape h hK
  rw [hx] at hA
  refine (show ¬ DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update v "x" 0) (palindromicRule positive).result from ?_) (hA ?_ 0 ?_).1.self_of_nhds
  · cases positive <;> intro h
    · have hn := h.2.2.2
      norm_num [evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Function.update, v,
        palindromicComplexSample, Complex.cpow_ofNat, Complex.cpow_neg, Complex.cpow_one, complex_sqrt_one,
        Complex.mem_slitPlane_iff] at hn
    · have hn := h.2.2
      norm_num [evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Function.update, v,
        palindromicComplexSample, Complex.cpow_ofNat, Complex.cpow_neg, Complex.cpow_one, complex_sqrt_one,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mem_slitPlane_iff, pow_two] at hn
  · cases positive <;> norm_num [palindromicRule,
      rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm,
      rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm,
      v, palindromicComplexSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.cpow_ofNat]
  · have ha : v "a" ≠ 0 := by norm_num [v, palindromicComplexSample]
    have hd : v "d" ≠ 0 := by norm_num [v, palindromicComplexSample]
    have he : v "e" = v "d" * v "b" / v "a" := by simp [v, palindromicComplexSample]
    have hg : v "g" = -v "f" := by norm_num [v, palindromicComplexSample]
    let a := v "a"; let b := v "b"; let k := palindromicK v
    have hp : palindromicP a b k 0 ∈ Complex.slitPlane := Or.inl (by norm_num [a, v, palindromicComplexSample, palindromicP, palindromicQ])
    have hq : palindromicQ a b 0 ≠ 0 := by norm_num [a, v, palindromicComplexSample, palindromicQ]
    have hnP := (hasDerivAt_palindromic_p a b k 0).continuousAt (Complex.isOpen_slitPlane.mem_nhds hp)
    have hnQ := (show ContinuousAt (palindromicQ a b) 0 from by unfold palindromicQ; fun_prop) (isOpen_ne.mem_nhds hq)
    filter_upwards [hnP, hnQ] with x hxP hxQ
    exact (palindromic_read_body _ PowerDerivativeLaws.complex positive v x ha hd he hg).1.mpr
      ⟨⟨intValue_complex_two, .inl hxP⟩, hxQ, (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hxP)⟩

/-- At `a=c=d=f=1`, `b=e=4i`, `g=-1`, `x=0`, the `arctan` argument is `2i`. -/
theorem rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm_not_holds_complex :
    ¬ rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm.HoldsForAllExponents .complex :=
  pal_principal_refute true

/-- At `a=d=f=1`, `b=e=4`, `c=3`, `g=-1`, `x=0`, the `arctanh` argument is `2`. -/
theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm_not_holds_complex :
    ¬ rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm.HoldsForAllExponents .complex :=
  pal_principal_refute false

end OSR.Rubi
