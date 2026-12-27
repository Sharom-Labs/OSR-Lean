module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.ProofsPalindromicQuartic
public import OSR.Toolkit.RuleApplicability
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Real primitives of the two palindromic quartic rules

The arctangent formula needs no added restriction. The hyperbolic formula
needs absolute logarithms and a separate primitive when the quartic is a square. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

attribute [local simp] intValue_neg_one intValue_two intValue_three intValue_four

def palindromicRealResult (square : Bool) : Expr :=
  let M := Expr.app2 .mul; let D := Expr.app2 .div; let S := Expr.app2 .sub; let A := Expr.app2 .add
  let logAbs := fun x => Expr.app1 .ln (.app1 .abs x)
  let r := palindromicRExpr false
  let f := D (.var "f") (.var "d")
  M f (if square then D (M (D palindromicWExpr palindromicRootExpr) (logAbs (D palindromicQExpr palindromicWExpr))) (.var "b")
    else D (S (logAbs (S palindromicSExpr r)) (logAbs (A palindromicSExpr r))) (M (.int 2) r))

def palindromicRealVariant (square : Bool) (suffix : String) : CalculusRule :=
  let r := palindromicRule false
  { r with id := r.id ++ suffix, result := palindromicRealResult square
           conditions := r.conditions ++ [palindromicDeltaCondition square] }

def rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormRealLogarithms : CalculusRule :=
  palindromicRealVariant false "RealLogarithms"

def rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormRealSquare : CalculusRule :=
  palindromicRealVariant true "RealSquare"

private def palRoot (v : String → ℝ) (x : ℝ) : ℝ := Real.sqrt (palindromicP (v "a") (v "b") (palindromicK v) x)

private def palR (positive : Bool) (v : String → ℝ) : ℝ :=
  Real.sqrt ((v "a") ^ 2 * (if positive then palindromicK v else -palindromicK v)) / v "a"

private theorem palR_sq (positive : Bool) (v : String → ℝ) (ha : v "a" ≠ 0)
    (h : 0 < (v "a") ^ 2 * (if positive then palindromicK v else -palindromicK v)) :
    palR positive v ≠ 0 ∧ palR positive v ^ 2 = (if positive then palindromicK v else -palindromicK v) := by
  refine ⟨div_ne_zero (Real.sqrt_pos.2 h).ne' ha, ?_⟩
  rw [palR, div_pow, Real.sq_sqrt h.le]
  field_simp

private theorem palRoot_deriv (v : String → ℝ) (x : ℝ) (h : 0 < palindromicP (v "a") (v "b") (palindromicK v) x) :
    HasDerivAt (palRoot v) (palindromicP' (v "a") (v "b") (palindromicK v) x / (2 * palRoot v x)) x := by
  exact (hasDerivAt_palindromic_p (v "a") (v "b") (palindromicK v) x).sqrt h.ne'

private theorem palRoot_pos {v : String → ℝ} {x : ℝ} (h : FieldInterpretation.real.rootDefined
    (palindromicP (v "a") (v "b") (palindromicK v) x) 2 ∧ palRoot v x ≠ 0) :
    0 < palindromicP (v "a") (v "b") (palindromicK v) x := by
  exact lt_of_le_of_ne h.1.2 (fun he => h.2 (by simp [palRoot, ← he]))

private theorem palindromic_arctan_semantics (v : String → ℝ) (x : ℝ) (ha : v "a" ≠ 0) (hd : v "d" ≠ 0)
    (hD : 0 < v "a" ^ 2 * palindromicK v) (h : 0 < palindromicP (v "a") (v "b") (palindromicK v) x) :
    let r := (palindromicRule true).result
    let w := Function.update v "x" x
    DefinedWithPowers .real PowerExtension.real w r ∧
    evalWithPowers .real PowerExtension.real w r = (v "f" / v "d") *
      (Real.arctan (palindromicS (v "a") (v "b") (palindromicK v) (palRoot v) x / palR true v) / palR true v) := by
  have hr := (Real.sqrt_pos.2 h).ne'
  have hR := (Real.sqrt_pos.2 hD).ne'
  have hpoly : v "a" + v "b" * x + v "c" * x ^ 2 + v "b" * x ^ 3 + v "a" * x ^ 4 =
      palindromicP (v "a") (v "b") (palindromicK v) x := by unfold palindromicP palindromicQ palindromicK; ring
  have hV : v "a" * v "b" + (4 * v "a" ^ 2 + v "b" ^ 2 + -(2 * v "a" * v "c")) * x + v "a" * v "b" * x ^ 2 =
      palindromicV (v "a") (v "b") (palindromicK v) x := by unfold palindromicV palindromicQ palindromicK; ring
  have hi := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real
    (Function.update v "x" x) (e := (palindromicRule true).result) rfl
  dsimp only
  rw [hi.1.1, hi.2.1]
  have hz : v "a" ^ 2 * (2 * v "a" + -v "c") = v "a" ^ 2 * palindromicK v := by rw [palindromicK, sub_eq_add_neg]
  simp [palindromicRule, rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm,
    Defined, eval, FieldInterpretation.real, zpow_natCast, hpoly, hV, hz, hD.le, h.le, hR, hr, hd,
    palindromicS, palR, palRoot, -Real.sqrt_div, -Real.sqrt_div']
  set R := √(v "a" ^ 2 * palindromicK v)
  set U := √(palindromicP (v "a") (v "b") (palindromicK v) x)
  set V := palindromicV (v "a") (v "b") (palindromicK v) x
  rw [show V / (2 * v "a" * U) / (R / v "a") = V * (2 * R * U)⁻¹ by field_simp]
  simp only [mul_inv_rev, div_eq_mul_inv, inv_inv]
  ring

/-- The printed arctangent formula holds on the full real source domain. -/
theorem rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm_holds_real :
    rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents .real PowerExtension.real "x" (palindromicRule true).conditions
    (palindromicRule true).body (palindromicRule true).result
  intro v hc t ht
  obtain ⟨ha, _, hd, _, he, hg, hD⟩ := palindromic_read_conditions _ PowerDerivativeLaws.real true v hc
  have hD' : 0 < v "a" ^ 2 * palindromicK v := hD
  have hbody := fun x => palindromic_read_body _ PowerDerivativeLaws.real true v x ha hd he hg
  have hf := ht.mono fun x hx => (hbody x).1.mp hx
  have hpositive := hf.mono fun _ hx => palRoot_pos ⟨hx.1, hx.2.2⟩
  refine ⟨hpositive.mono fun x hx => (palindromic_arctan_semantics v x ha hd hD' hx).1, ?_⟩
  obtain ⟨hq0, hq⟩ := palR_sq true v ha hD'
  have d := (hasDerivAt_palindromic_arctan (root := palRoot v) ha hf.self_of_nhds.2.2
    (Real.sq_sqrt hpositive.self_of_nhds.le) hq hq0 hf.self_of_nhds.2.1 (palRoot_deriv v t hpositive.self_of_nhds)).const_mul (v "f" / v "d")
  rw [(hbody t).2]
  exact d.congr_of_eventuallyEq (hpositive.mono fun x hx => (palindromic_arctan_semantics v x ha hd hD' hx).2)

private def palindromicRealPrimitive (square : Bool) (v : String → ℝ) (x : ℝ) : ℝ :=
  let a := v "a"; let b := v "b"; let k := palindromicK v
  let Q := palindromicQ a b x; let W := palindromicW a b x
  let S := palindromicS a b k (palRoot v) x; let r := palR false v
  (v "f" / v "d") * (if square then W / palRoot v x * Real.log (Q / W) / b
    else (Real.log (S - r) - Real.log (S + r)) / (2 * r))

private theorem palindromic_real_log_semantics (square : Bool) (v : String → ℝ) (x : ℝ)
    (ha : v "a" ≠ 0) (hb : v "b" ≠ 0) (hd : v "d" ≠ 0)
    (hD : 0 < v "a" ^ 2 * -palindromicK v) (h : 0 < palindromicP (v "a") (v "b") (palindromicK v) x)
    (hQ : palindromicQ (v "a") (v "b") x ≠ 0)
    (hΔ : if square then palindromicDelta (v "a") (v "b") (palindromicK v) = 0
      else palindromicDelta (v "a") (v "b") (palindromicK v) ≠ 0) :
    let w := Function.update v "x" x
    DefinedWithPowers .real PowerExtension.real w (palindromicRealResult square) ∧
      evalWithPowers .real PowerExtension.real w (palindromicRealResult square) = palindromicRealPrimitive square v x := by
  dsimp only
  have hl : hasOnlyIntegerLiteralExponents (palindromicRealResult square) = true := by cases square <;> rfl
  have hi := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real
    (Function.update v "x" x) hl
  rw [hi.1.1, hi.2.1]
  have hroot : palRoot v x ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have hs : palRoot v x ^ 2 = palindromicP (v "a") (v "b") (palindromicK v) x := Real.sq_sqrt h.le
  have hR := (Real.sqrt_pos.2 hD).ne'
  have hD' : 0 ≤ -(v "a" ^ 2 * palindromicK v) := by simpa only [mul_neg] using hD.le
  have hRn : √(-(v "a" ^ 2 * palindromicK v)) ≠ 0 := by simpa only [mul_neg] using hR
  have hle := h.le
  have hNeg : -(v "a" ^ 2 * (2 * v "a" - v "c")) = v "a" ^ 2 * (v "c" - 2 * v "a") := by ring
  cases square
  · obtain ⟨hr0, hr⟩ := palR_sq false v ha hD
    obtain ⟨_, hm, hp⟩ := palindromic_s_factors ha hroot hs hr hΔ hQ
    simp [palindromicRealResult, palindromicRealPrimitive, palindromicQExpr, palindromicRootExpr, palindromicRExpr,
      palindromicSExpr, palindromicKExpr, Defined, eval, FieldInterpretation.real, zpow_natCast, ha, hd,
      palindromicP, palindromicQ, palindromicK, palindromicV, palindromicS, palRoot, palR, Real.log_abs,
      mul_neg, hNeg, -Real.sqrt_div, -Real.sqrt_div'] at hle hroot hD' hRn hm hp ⊢
    simp_all
  · have hW := palindromic_w_ne_zero ha hroot hs hΔ
    simp [palindromicRealResult, palindromicRealPrimitive, palindromicQExpr, palindromicRootExpr, palindromicWExpr,
      palindromicKExpr, Defined, eval, FieldInterpretation.real, zpow_natCast, hd, hb, palindromicP, palindromicQ,
      palindromicW, palindromicK, palRoot, Real.log_abs] at hle hroot hQ hW ⊢
    simp_all

private theorem palindromic_real_log_holds (square : Bool) (suffix : String) :
    (palindromicRealVariant square suffix).HoldsOffAllCuts .real := by
  change AntiderivativeHoldsForAllExponents .real PowerExtension.real "x" (palindromicRealVariant square suffix).conditions
    (palindromicRule false).body (palindromicRealResult square)
  intro v hc t ht
  obtain ⟨ha, hb, hd, _, he, hg, hD⟩ := palindromic_read_conditions _ PowerDerivativeLaws.real false v
    (fun c hm => hc c (List.mem_append_left _ hm))
  have hD' : 0 < v "a" ^ 2 * -palindromicK v := by
    change v "a" ^ 2 * palindromicK v < 0 at hD
    rw [mul_neg]; exact neg_pos.2 hD
  have hΔ := (palindromic_delta_condition _ PowerDerivativeLaws.real square v).1
    (hc _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hbody := fun x => palindromic_read_body _ PowerDerivativeLaws.real false v x ha hd he hg
  have hf := ht.mono fun x hx => (hbody x).1.mp hx
  have hpositive := hf.mono fun _ hx => palRoot_pos ⟨hx.1, hx.2.2⟩
  have hsem := fun x h hQ => palindromic_real_log_semantics square v x ha hb hd hD' h hQ hΔ
  refine ⟨hf.mono fun x hx => (hsem x (palRoot_pos ⟨hx.1, hx.2.2⟩) hx.2.1).1, ?_⟩
  have hR : palRoot v t ≠ 0 := hf.self_of_nhds.2.2
  have hP : palRoot v t ^ 2 = palindromicP (v "a") (v "b") (palindromicK v) t := Real.sq_sqrt hpositive.self_of_nhds.le
  have hdR := palRoot_deriv v t hpositive.self_of_nhds
  have hQ := hf.self_of_nhds.2.1
  rw [(hbody t).2]
  have hd' : HasDerivAt (palindromicRealPrimitive square v)
      ((v "f" / v "d") * (v "a" * (1-t^2) / (palindromicQ (v "a") (v "b") t * palRoot v t))) t := by
    cases square
    · obtain ⟨hr0, hr⟩ := palR_sq false v ha hD'
      exact (hasDerivAt_palindromic_log_real ha hR hP hr hr0 hΔ hQ hdR).const_mul _
    · exact (hasDerivAt_palindromic_square_log_real ha hb hR hP hΔ hQ hdR).const_mul _
  exact hd'.congr_of_eventuallyEq (hf.mono fun x hx => (hsem x (palRoot_pos ⟨hx.1, hx.2.2⟩) hx.2.1).2)

theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormRealLogarithms_holds_real :
    rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormRealLogarithms.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  palindromic_real_log_holds false _

theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormRealSquare_holds_real :
    rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormRealSquare.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  palindromic_real_log_holds true _

/-- At zero both source factors equal one; the negative guard includes both discriminant cases. -/
def palindromicRealSample (positive square : Bool) (s : String) : ℝ :=
  if s = "b" ∨ s = "e" then (if positive then 1 else if square then 2 else 4)
  else if s = "c" then (if positive then 1 else 3)
  else if s = "g" then -1 else 1

private theorem palindromic_real_sample (positive square : Bool) :
    let r := if positive then palindromicRule true else palindromicRealVariant square ""
    RealRuleAppliesAt r (palindromicRealSample positive square) 0 := by
  let v := palindromicRealSample positive square
  have hbody := palindromic_read_body _ PowerDerivativeLaws.real positive v
  have ha : v "a" ≠ 0 := by norm_num [v, palindromicRealSample]
  have hd : v "d" ≠ 0 := by norm_num [v, palindromicRealSample]
  have he : v "e" = v "d" * v "b" / v "a" := by simp [v, palindromicRealSample]
  have hg : v "g" = -v "f" := by norm_num [v, palindromicRealSample]
  have hP : 0 < palindromicP (v "a") (v "b") (palindromicK v) 0 := by
    norm_num [palindromicP, palindromicQ, v, palindromicRealSample]
  have hQ : palindromicQ (v "a") (v "b") 0 ≠ 0 := by norm_num [palindromicQ, v, palindromicRealSample]
  have hPn : ∀ᶠ x in 𝓝 0, 0 < palindromicP (v "a") (v "b") (palindromicK v) x :=
    (hasDerivAt_palindromic_p (v "a") (v "b") (palindromicK v) 0).continuousAt (isOpen_lt' 0 |>.mem_nhds hP)
  have hQn : ∀ᶠ x in 𝓝 0, palindromicQ (v "a") (v "b") x ≠ 0 :=
    (show ContinuousAt (palindromicQ (v "a") (v "b")) 0 from by unfold palindromicQ; fun_prop)
      (isOpen_ne.mem_nhds hQ)
  refine ⟨?_, ?_⟩
  · intro c hc
    cases positive <;> cases square <;>
      simp [palindromicRule, palindromicRealVariant, palindromicDeltaCondition,
        rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm,
        rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm] at hc <;>
      (repeat' rcases hc with hc | hc) <;>
      norm_num [Condition.Holds, Defined, eval, palindromicRealSample, palindromicDeltaExpr, palindromicKExpr,
        FieldInterpretation.real, zpow_natCast]
  · filter_upwards [hPn, hQn] with x hx hxQ
    have h : (if positive then palindromicRule true else palindromicRealVariant square "").body = (palindromicRule positive).body := by
      cases positive <;> rfl
    change Defined FieldInterpretation.real (Function.update v "x" x) (if positive then palindromicRule true else palindromicRealVariant square "").body
    rw [h, ← (evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents PowerDerivativeLaws.real _
      (e := (palindromicRule positive).body) (by cases positive <;> rfl)).2.1]
    exact (hbody x ha hd he hg).1.mpr ⟨⟨intValue_real_two, hx.le⟩, hxQ, (Real.sqrt_pos.2 hx).ne'⟩

theorem rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm_applies_real :
    RealRuleAppliesAt rubi01_03_02Rule017QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm
      (palindromicRealSample true false) 0 := palindromic_real_sample true false

theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormRealLogarithms_applies_real :
    RealRuleAppliesAt rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormRealLogarithms
      (palindromicRealSample false false) 0 := palindromic_real_sample false false

theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormRealSquare_applies_real :
    RealRuleAppliesAt rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedFormRealSquare
      (palindromicRealSample false true) 0 := palindromic_real_sample false true

/-- At `a=d=f=1`, `b=e=4`, `c=3`, `g=-1`, `x=0`, the first argument of the result is `arctanh(2)`. -/
theorem rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm_not_holds_real :
    ¬ rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm.HoldsForAllExponents .real := by
  let v := palindromicRealSample false false
  have hs := (palindromic_real_sample false false)
  change ¬ AntiderivativeHoldsForAllExponents .real PowerExtension.real "x" (palindromicRule false).conditions
    (palindromicRule false).body (palindromicRule false).result
  apply not_antiderivativeHoldsForAllExponents_of_result_not_defined v 0
  · norm_num [palindromicRule, rubi01_03_02Rule018QuadraticBinomialOverProductOfQuadraticAndSqrtQuarticClosedForm,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
      Real.rpow_two, v, palindromicRealSample]
  · exact hs.2.mono fun x h => (evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents
      PowerDerivativeLaws.real (Function.update v "x" x) (e := (palindromicRule false).body) rfl).2.1.mpr h
  · intro h
    have h' := h.2.2
    norm_num [evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_two, Function.update,
      v, palindromicRealSample] at h'

end OSR.Rubi
