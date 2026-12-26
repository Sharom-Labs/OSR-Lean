module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_03_02.ProofsPalindromicQuartic
import OSR.FractionalPower.WithExt
import OSR.Semantics
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Complex logarithm charts of the palindromic quartic

For either sign of the original discriminant, split the square quartic from
its complement. Each rational logarithm argument is nonzero wherever the
source is defined, so opposite signs give complementary principal cuts. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "𝕀" E => FieldInterpretation.complex.withHeadInterpretation E
local notation "𝕡" E => PowerExtension.complexWithHeads E
attribute [local simp] intValue_neg_one intValue_two

def palindromicComplexRExpr (positive : Bool) : Expr :=
  if positive then .app2 .mul (.app1 .exp (.app2 .div (.app1 .ln (.int (-1))) (.int 2))) (palindromicRExpr true)
  else palindromicRExpr false

def palindromicComplexCut (positive square : Bool) (σ : ℤ) : Expr :=
  let D := Expr.app2 .div; let r := palindromicComplexRExpr positive
  .app2 .mul (.int σ) (if square then D palindromicQExpr palindromicWExpr
    else D (.app2 .sub palindromicSExpr r) (.app2 .add palindromicSExpr r))

def palindromicComplexResult (positive square : Bool) (σ : ℤ) : Expr :=
  let M := Expr.app2 .mul; let D := Expr.app2 .div
  let log := Expr.app1 .ln (palindromicComplexCut positive square σ)
  M (D (.var "f") (.var "d")) (if square then D (M (D palindromicWExpr palindromicRootExpr) log) (.var "b")
    else D log (M (.int 2) (palindromicComplexRExpr positive)))

def palindromicComplexVariant (positive square : Bool) (σ : ℤ) (suffix : String) : CalculusRule :=
  let r := palindromicRule positive
  { r with id := r.id ++ suffix, result := palindromicComplexResult positive square σ
           conditions := r.conditions ++ [palindromicDeltaCondition square]
           offCutComplex := [palindromicComplexCut positive square σ] }

def palComplexRoot (v : String → ℂ) (x : ℂ) : ℂ := ComplexFunctions.sqrt (palindromicP (v "a") (v "b") (palindromicK v) x)

def palComplexD (positive : Bool) (v : String → ℂ) : ℂ :=
  if positive then v "a" ^ 2 * palindromicK v else -(v "a" ^ 2 * palindromicK v)

def palComplexR (positive : Bool) (v : String → ℂ) : ℂ :=
  let r := ComplexFunctions.sqrt (palComplexD positive v) / v "a"
  if positive then Complex.I * r else r

def palComplexCutEval (positive square : Bool) (σ : ℤ) (v : String → ℂ) (x : ℂ) : ℂ :=
  (σ : ℂ) * (if square then palindromicQ (v "a") (v "b") x / palindromicW (v "a") (v "b") x
    else palindromicLogRatio (v "a") (v "b") (palindromicK v) (palComplexR positive v) (palComplexRoot v) x)

private theorem pal_complex_i : Complex.exp (Complex.log (-1) / 2) = Complex.I := by
  rw [Complex.log_neg_one, show (Real.pi : ℂ) * Complex.I / 2 = (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

theorem pal_complex_read (E : HeadInterpretation ℂ) (positive square : Bool) (σ : ℤ) (suffix : String)
    (v : String → ℂ) (hc : ∀ c ∈ (palindromicComplexVariant positive square σ suffix).conditions,
      ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c) :
    v "a" ≠ 0 ∧ v "b" ≠ 0 ∧ v "d" ≠ 0 ∧ v "f" ≠ 0 ∧ v "e" = v "d" * v "b" / v "a" ∧ v "g" = -v "f" ∧
    palComplexD positive v ∈ Complex.slitPlane ∧ palComplexR positive v ≠ 0 ∧ palComplexR positive v ^ 2 = -palindromicK v ∧
    (if square then palindromicDelta (v "a") (v "b") (palindromicK v) = 0 else palindromicDelta (v "a") (v "b") (palindromicK v) ≠ 0) := by
  let L := PowerDerivativeLaws.complexWithHeads E
  obtain ⟨ha, hb, hd, hf, he, hg, hD⟩ := palindromic_read_conditions _ L positive v
    (fun c hm => hc c (List.mem_append_left _ hm))
  have hΔ := (palindromic_delta_condition _ L square v).1 (hc _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hD' : palComplexD positive v ∈ Complex.slitPlane := by
    apply Or.inl
    cases positive
    · change 0 < (-(v "a" ^ 2 * palindromicK v)).re
      rw [Complex.neg_re]
      exact neg_pos.2 hD.2.2
    · exact hD.2.2
  have hn := div_ne_zero ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hD')) ha
  refine ⟨ha, hb, hd, hf, he, hg, hD', ?_, ?_, hΔ⟩
  · cases positive
    · exact hn
    · exact mul_ne_zero Complex.I_ne_zero hn
  · cases positive <;>
      simp only [palComplexR, palComplexD, Bool.false_eq_true, ite_false, ite_true, mul_pow, Complex.I_sq, div_pow, Registry.complex_sqrt_sq] <;>
      field_simp <;> ring

theorem pal_complex_cut_eval (E : HeadInterpretation ℂ) (positive square : Bool) (σ : ℤ) (v : String → ℂ) (x : ℂ) :
    evalWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x) (palindromicComplexCut positive square σ) =
      palComplexCutEval positive square σ v x := by
  have hi : hasOnlyIntegerLiteralExponents (palindromicComplexCut positive square σ) = true := by
    cases positive <;> cases square <;> rfl
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _ hi).1.1]
  cases positive <;> cases square <;> simp [palindromicComplexCut, palindromicComplexRExpr, palindromicRExpr,
    palindromicSExpr, palindromicRootExpr, palindromicQExpr, palindromicKExpr, palindromicWExpr, palComplexCutEval,
    palindromicLogRatio, palindromicS, palindromicV, palComplexRoot, palComplexR, palComplexD, palindromicP, palindromicQ,
    palindromicW, palindromicK, eval, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, zpow_natCast, pal_complex_i]

private def palComplexPrimitive (positive square : Bool) (σ : ℤ) (v : String → ℂ) (x : ℂ) : ℂ :=
  let L := Complex.log (palComplexCutEval positive square σ v x)
  (v "f" / v "d") * (if square then palindromicW (v "a") (v "b") x / palComplexRoot v x * L / v "b"
    else L / (2 * palComplexR positive v))

private theorem pal_complex_result_eval (E : HeadInterpretation ℂ) (positive square : Bool) (σ : ℤ) (v : String → ℂ) (x : ℂ) :
    evalWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x) (palindromicComplexResult positive square σ) =
      palComplexPrimitive positive square σ v x := by
  dsimp only [palindromicComplexResult, evalWithPowers]
  split <;> simp only [evalWithPowers, pal_complex_cut_eval]
  all_goals cases positive <;> cases square <;>
    simp_all [palComplexPrimitive, palComplexRoot, palComplexR, palComplexD, palindromicComplexRExpr,
      palindromicRExpr, palindromicRootExpr, palindromicQExpr, palindromicKExpr, palindromicWExpr,
      palindromicP, palindromicQ, palindromicW, palindromicK, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_ofNat, pal_complex_i]

theorem pal_complex_cut_defined (E : HeadInterpretation ℂ) (positive square : Bool) (σ : ℤ) (v : String → ℂ) (x : ℂ)
    (ha : v "a" ≠ 0) (hD : palComplexD positive v ∈ Complex.slitPlane)
    (hP : palindromicP (v "a") (v "b") (palindromicK v) x ∈ Complex.slitPlane)
    (hden : if square then palindromicW (v "a") (v "b") x ≠ 0 else
      palindromicS (v "a") (v "b") (palindromicK v) (palComplexRoot v) x + palComplexR positive v ≠ 0) :
    DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x) (palindromicComplexCut positive square σ) := by
  have hi : hasOnlyIntegerLiteralExponents (palindromicComplexCut positive square σ) = true := by
    cases positive <;> cases square <;> rfl
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _ hi).2.1]
  have hr := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hP)
  have h2a : (2 : ℂ) * v "a" ≠ 0 := mul_ne_zero (by norm_num) ha
  cases positive <;> cases square <;> simp [palindromicComplexCut, palindromicComplexRExpr, palindromicRExpr,
    palindromicSExpr, palindromicRootExpr, palindromicQExpr, palindromicKExpr, palindromicWExpr, palComplexCutEval,
    palindromicLogRatio, palindromicS, palindromicV, palComplexRoot, palComplexR, palComplexD, palindromicP, palindromicQ,
    palindromicW, palindromicK, Defined, eval, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    zpow_natCast, pal_complex_i, ha, h2a] at hden hD hP hr ⊢ <;> simp_all

private theorem pal_complex_result_defined (E : HeadInterpretation ℂ) (positive square : Bool) (σ : ℤ) (v : String → ℂ) (x : ℂ)
    (ha : v "a" ≠ 0) (hb : v "b" ≠ 0) (hd : v "d" ≠ 0) (hR : palComplexR positive v ≠ 0)
    (hD : palComplexD positive v ∈ Complex.slitPlane)
    (hP : palindromicP (v "a") (v "b") (palindromicK v) x ∈ Complex.slitPlane)
    (hc : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x) (palindromicComplexCut positive square σ))
    (hn : evalWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x) (palindromicComplexCut positive square σ) ≠ 0) :
    DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x) (palindromicComplexResult positive square σ) := by
  have hi : hasOnlyIntegerLiteralExponents (palindromicComplexCut positive square σ) = true ∧
      hasOnlyIntegerLiteralExponents (palindromicComplexResult positive square σ) = true := by
    cases positive <;> cases square <;> exact ⟨rfl, rfl⟩
  let L := PowerDerivativeLaws.complexWithHeads E
  have h := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents L (Function.update v "x" x) hi.1
  rw [h.1.1] at hn
  rw [h.2.1] at hc
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hc hn
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents L _ hi.2).2.1]
  have hr := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hP)
  cases positive <;> cases square <;>
    simp [palindromicComplexResult, palindromicComplexRExpr, palindromicRExpr, palindromicRootExpr,
      palindromicQExpr, palindromicKExpr, palindromicWExpr, palComplexR, palComplexD, palindromicP, palindromicQ,
      palindromicW, palindromicK, Defined, eval, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      zpow_natCast, pal_complex_i, ha, hb, hd, hc, hn] at hD hP hR hr ⊢ <;> simp_all

theorem pal_complex_root_deriv (v : String → ℂ) (x : ℂ)
    (hx : palindromicP (v "a") (v "b") (palindromicK v) x ∈ Complex.slitPlane) :
    HasDerivAt (palComplexRoot v) (palindromicP' (v "a") (v "b") (palindromicK v) x / (2 * palComplexRoot v x)) x := by
  have H := (complex_root_sq_eq_and_hasDerivAt _ ⟨intValue_complex_two, .inl hx⟩ ((complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hx))).2
  refine (H.comp x (hasDerivAt_palindromic_p (v "a") (v "b") (palindromicK v) x)).congr_deriv ?_
  exact mul_comm _ _

theorem pal_complex_body (E : HeadInterpretation ℂ) (positive : Bool) (v : String → ℂ) (x : ℂ)
    (ha : v "a" ≠ 0) (hd : v "d" ≠ 0) (he : v "e" = v "d" * v "b" / v "a") (hg : v "g" = -v "f") :
    DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x) (palindromicRule positive).body ↔
      palindromicP (v "a") (v "b") (palindromicK v) x ∈ Complex.slitPlane ∧ palindromicQ (v "a") (v "b") x ≠ 0 := by
  rw [(palindromic_read_body _ (PowerDerivativeLaws.complexWithHeads E) positive v x ha hd he hg).1]
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    intValue_complex_two, true_and, ne_eq, complex_sqrt_eq_zero]
  exact ⟨fun h => ⟨h.1.resolve_right h.2.2, h.2.1⟩, fun h => ⟨.inl h.1, h.2, Complex.slitPlane_ne_zero h.1⟩⟩

theorem pal_complex_cut_data (E : HeadInterpretation ℂ) (positive square : Bool) (σ : ℤ) (v : String → ℂ) (x : ℂ)
    (hσ : (σ : ℂ) ≠ 0) (ha : v "a" ≠ 0) (hb : v "b" ≠ 0)
    (hD : palComplexD positive v ∈ Complex.slitPlane) (hr0 : palComplexR positive v ≠ 0)
    (hk : palComplexR positive v ^ 2 = -palindromicK v)
    (hΔ : if square then palindromicDelta (v "a") (v "b") (palindromicK v) = 0 else palindromicDelta (v "a") (v "b") (palindromicK v) ≠ 0)
    (hP : palindromicP (v "a") (v "b") (palindromicK v) x ∈ Complex.slitPlane) (hQ : palindromicQ (v "a") (v "b") x ≠ 0) :
    DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x) (palindromicComplexCut positive square σ) ∧
    palComplexCutEval positive square σ v x ≠ 0 ∧ ∃ d : ℂ, HasDerivAt (palComplexCutEval positive square σ v) d x ∧
      (1 - x ^ 2 ≠ 0 → d ≠ 0) := by
  have hroot : palComplexRoot v x ≠ 0 := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hP)
  have hsq : palComplexRoot v x ^ 2 = palindromicP (v "a") (v "b") (palindromicK v) x := Registry.complex_sqrt_sq _
  cases square
  · obtain ⟨_, hm, hp⟩ := palindromic_s_factors ha hroot hsq hk hΔ hQ
    refine ⟨pal_complex_cut_defined E positive false σ v x ha hD hP hp,
      mul_ne_zero hσ (div_ne_zero hm hp), _, (hasDerivAt_palindromic_ratio ha hroot hsq hk hΔ hQ
        (pal_complex_root_deriv v x hP)).const_mul _, ?_⟩
    exact fun hx => mul_ne_zero hσ (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr0)
      (div_ne_zero (mul_ne_zero ha hx) (mul_ne_zero hQ hroot))) (div_ne_zero hm hp))
  · have hW := palindromic_w_ne_zero ha hroot hsq hΔ
    refine ⟨pal_complex_cut_defined E positive true σ v x ha hD hP hW,
      mul_ne_zero hσ (div_ne_zero hQ hW), _, (hasDerivAt_palindromic_q_over_w hW).const_mul _, ?_⟩
    exact fun hx => mul_ne_zero hσ (div_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hx) (pow_ne_zero _ hW))

private theorem pal_complex_chart (E : HeadInterpretation ℂ) (positive square : Bool) (σ : ℤ) (suffix : String) :
    AntiderivativeHoldsForAllExponents (𝕀 E) (𝕡 E) "x" (palindromicComplexVariant positive square σ suffix).conditions
      (undefinedOnBranchCutsOf (palindromicRule positive).body [palindromicComplexCut positive square σ])
      (palindromicComplexResult positive square σ) := by
  intro v hc t ht
  obtain ⟨ha, hb, hd, _, he, hg, hD, hR, hsq, hΔ⟩ := pal_complex_read E positive square σ suffix v hc
  have hF := ht.mono fun x hx => (pal_complex_body E positive v x ha hd he hg).mp
    ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hx).1
  have hCut := ht.mono fun _ hx => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hx).2 _ (List.mem_singleton_self _)
  refine ⟨(hF.and hCut).mono fun x hx => pal_complex_result_defined E positive square σ v x ha hb hd hR hD hx.1.1 hx.2.1
    (Complex.slitPlane_ne_zero hx.2.2), ?_⟩
  have hP := hF.self_of_nhds.1
  have hQ := hF.self_of_nhds.2
  have h0 : palComplexRoot v t ≠ 0 := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hP)
  have hp : palComplexRoot v t ^ 2 = palindromicP (v "a") (v "b") (palindromicK v) t := Registry.complex_sqrt_sq _
  have hcut := hCut.self_of_nhds.2
  rw [pal_complex_cut_eval] at hcut
  simp only [evalWithPowers_undefinedOnBranchCutsOf, pal_complex_result_eval,
    (palindromic_read_body _ (PowerDerivativeLaws.complexWithHeads E) positive v t ha hd he hg).2]
  cases square
  · exact (hasDerivAt_palindromic_log_complex ha h0 hp hsq hR hΔ hQ (pal_complex_root_deriv v t hP) hcut).const_mul _
  · exact (hasDerivAt_palindromic_square_log_complex ha hb h0 hp hΔ hQ (pal_complex_root_deriv v t hP) hcut).const_mul _

private theorem pal_complex_numer_often (t : ℂ) : ∀ᶠ x in 𝓝[≠] t, 1 - x ^ 2 ≠ 0 := by
  have hav (a : ℂ) : ∀ᶠ x in 𝓝[≠] t, x ≠ a := by
    rcases eq_or_ne t a with rfl | h
    · exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
  filter_upwards [hav 1, hav (-1)] with x hp hn
  rw [show 1 - x ^ 2 = -(x - 1) * (x - (-1)) by ring]
  exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hp)) (sub_ne_zero.mpr hn)

private theorem pal_complex_thin (E : HeadInterpretation ℂ) (positive square : Bool) (σ : ℤ) (suffix : String) (hσ : (σ : ℂ) ≠ 0) :
    BranchCutsAreThin (𝕀 E) (𝕡 E) "x" (palindromicComplexVariant positive square σ suffix).conditions
      (palindromicRule positive).body [palindromicComplexCut positive square σ] := by
  refine branchCutsAreThin_of_frequently_nonzero_derivative fun v hc t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨ha, hb, hd, _, he, hg, hD, hr, hk, hΔ⟩ := pal_complex_read E positive square σ suffix v hc
  have hF := ht.mono fun x hx => (pal_complex_body E positive v x ha hd he hg).mp hx
  have hData := hF.mono fun x hx => pal_complex_cut_data E positive square σ v x hσ ha hb hD hr hk hΔ hx.1 hx.2
  have hdefined := hData.mono fun _ hx => hx.1
  have hcont : ∀ᶠ x in 𝓝 t, ContinuousAt (fun w => evalWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" w)
      (palindromicComplexCut positive square σ)) x := by
    filter_upwards [hData] with x hx
    obtain ⟨_, d, _⟩ := hx.2.2
    simpa only [pal_complex_cut_eval] using d.continuousAt
  refine Frequently.filter_mono ?_ (nhdsWithin_le_nhds : 𝓝[≠] t ≤ 𝓝 t)
  apply Filter.Eventually.frequently
  filter_upwards [pal_complex_numer_often t, nhdsWithin_le_nhds hData,
    nhdsWithin_le_nhds (eventually_eventually_nhds.2 hdefined),
    nhdsWithin_le_nhds (eventually_eventually_nhds.2 hcont)] with x hx hdata hxD hxC
  obtain ⟨d, hd', hd0⟩ := hdata.2.2
  exact ⟨hxD, hxC, d, hd0 hx, by simpa only [pal_complex_cut_eval] using hd'⟩

theorem pal_complex_holds (positive square : Bool) (σ : ℤ) (suffix : String) (hσ : (σ : ℂ) ≠ 0) :
    (palindromicComplexVariant positive square σ suffix).HoldsForAllExponentsWithHeads [] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  have hx : (palindromicRule positive).x = "x" := by cases positive <;> rfl
  have hs : (palindromicRule positive).shape = .antideriv := by cases positive <;> rfl
  have he : (palindromicRule positive).excluded = [] := by cases positive <;> rfl
  simp only [palindromicComplexVariant, CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.awayFromBranchCuts,
    CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, hx, hs, he]
  exact ⟨pal_complex_thin E positive square σ suffix hσ, pal_complex_chart E positive square σ suffix⟩

/-- The two signs cover every point in either discriminant case of the original source. -/
theorem pal_complex_charts_cover (E : HeadInterpretation ℂ) (positive square : Bool) (suffix : String) (v : String → ℂ) (t : ℂ)
    (hc : ∀ c ∈ (palindromicComplexVariant positive square 1 suffix).conditions,
      ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c)
    (hF : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" t) (palindromicRule positive).body) :
    let z := fun σ => evalWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" t) (palindromicComplexCut positive square σ)
    z 1 ∈ Complex.slitPlane ∨ z (-1) ∈ Complex.slitPlane := by
  obtain ⟨ha, hb, hd, _, he, hg, hD, hR, hk, hΔ⟩ := pal_complex_read E positive square 1 suffix v hc
  obtain ⟨hp, hq⟩ := (pal_complex_body E positive v t ha hd he hg).mp hF
  have h := (pal_complex_cut_data E positive square 1 v t (by norm_num) ha hb hD hR hk hΔ hp hq).2.1
  have hneg : palComplexCutEval positive square (-1) v t = -palComplexCutEval positive square 1 v t := by
    cases square <;> simp [palComplexCutEval]
  simp only [pal_complex_cut_eval, hneg]
  exact Complex.mem_slitPlane_or_neg_mem_slitPlane h

end OSR.Rubi
