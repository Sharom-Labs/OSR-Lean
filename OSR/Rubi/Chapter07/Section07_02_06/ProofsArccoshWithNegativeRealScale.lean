module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_06.StatedRules005To013
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.HalfAngleIntegralFunctions
import OSR.Toolkit.HalfAnglePairExamples
import OSR.Toolkit.SlitCoefficient
import OSR.Toolkit.VariableExcludedPoints
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.IntegerLiterals

@[expose] public noncomputable section

/-! # Real inverse hyperbolic cosine with negative outer slope -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

abbrev negArccoshScale : Expr := .app2 .mul (.int (-1)) (.var "b")

/-- The sign of the scale interchanges the two real error functions. -/
def arccoshNegativeScaleResult (inverse : Bool) : Expr → Expr
  | .app2 .root (.var "b") (.int 2) =>
    let r := Expr.app2 .root negArccoshScale (.int 2)
    if inverse then .app2 .mul (.int (-1)) r else r
  | .app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2) =>
    .app2 .root (.app2 .mul (.int 2) negArccoshScale) (.int 2)
  | .pow (.var "b") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))) =>
    .app2 .mul negArccoshScale (.app2 .root negArccoshScale (.int 2))
  | .head ⟨"rubi1", "Erf"⟩ e => .head ⟨"rubi1", "Erfi"⟩ (arccoshNegativeScaleResult inverse e)
  | .head ⟨"rubi1", "Erfi"⟩ e => .head ⟨"rubi1", "Erf"⟩ (arccoshNegativeScaleResult inverse e)
  | .app1 o e => .app1 o (arccoshNegativeScaleResult inverse e)
  | .app2 o e f => .app2 o (arccoshNegativeScaleResult inverse e) (arccoshNegativeScaleResult inverse f)
  | .pow e f => .pow (arccoshNegativeScaleResult inverse e) (arccoshNegativeScaleResult inverse f)
  | .cons e f => .cons (arccoshNegativeScaleResult inverse e) (arccoshNegativeScaleResult inverse f)
  | e => e

def arccoshAtNegativeScale (r : CalculusRule) (inverse : Bool) (id : String) : CalculusRule :=
  { r with
    id := id
    conditions := [.gt (.int 0) (.var "b"), .ne (.var "d") (.int 0)]
    result := arccoshNegativeScaleResult inverse r.result }

private abbrev arccoshRealInterp (E : HeadInterpretation ℝ) := FieldInterpretation.real.withHeadInterpretation E

private theorem hasDerivAt_erf_and_erfi_negative_linear_root (E : HeadInterpretation ℝ) {I : FieldInterpretation ℝ} (hI : I = arccoshRealInterp E)
    {GE GEi R : ℝ → ℝ} {R' a b x t : ℝ}
    (hE : ErfHeadHasItsMeaning I GE) (hEi : ErfiHeadHasItsMeaning I GEi)
    (hb : b < 0) (hR : HasDerivAt R R' t) (hs : R t ^ 2 = a + b * x) :
    HasDerivAt (fun v => I.root (I.pi * 2⁻¹) 2 *
        (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + -I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
          GE (R v * (I.root (2 * -b) 2)⁻¹))
      ((I.root (-b) 2)⁻¹ * R' * (I.fn .cosh (x * 2⁻¹) + I.fn .sinh (x * 2⁻¹))) t ∧
    HasDerivAt (fun v => I.root (I.pi * 2⁻¹) 2 *
        (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) + I.fn .sinh (a * (b⁻¹ * 2⁻¹))) *
          GEi (R v * (I.root (2 * -b) 2)⁻¹))
      ((I.root (-b) 2)⁻¹ * R' * (I.fn .cosh (x * 2⁻¹) - I.fn .sinh (x * 2⁻¹))) t := by
  subst I
  let L := HalfPowerDerivativeLaws.real E
  have hs' : R t ^ 2 = a + -b * -x := by rw [hs]; ring
  obtain ⟨hi, he⟩ := L.hasDerivAt_erfi_erf_root_linear hE hEi (b := -b) (x := -x)
    (show 0 < -b from neg_pos.mpr hb) hR hs'
  constructor
  · simpa [arccoshRealInterp, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      Real.cosh_neg, Real.sinh_neg, inv_neg, mul_neg, neg_mul, sub_eq_add_neg] using he
  · simpa [arccoshRealInterp, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      Real.cosh_neg, Real.sinh_neg, inv_neg, mul_neg, neg_mul, sub_eq_add_neg] using hi

/-- Use real error functions at a negative outer slope without changing the source. -/
def rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale : CalculusRule :=
  arccoshAtNegativeScale rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm false "integration.rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale"

def rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads : List HeadSemantics := rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

theorem rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale_holds_real :
    rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsForAllExponentsWithHeads rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads .real := by
  refine ⟨by simp [rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.erf, Heads.erfi], fun E hAdm => ?_⟩
  let I := arccoshRealInterp E
  let P := PowerExtension.realWithHeads E
  let C : HalfPowerDerivativeLaws I P := HalfPowerDerivativeLaws.real E
  let K : PowerDerivativeLaws I P := PowerDerivativeLaws.realWithHeads E
  let S : RadicandDerivativeLaws I P := RadicandDerivativeLaws.real E
  have hE := ErfHeadHasItsMeaning.real (E := E) (by simp [rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hAdm
  have hEi := ErfiHeadHasItsMeaning.real (E := E) (by simp [rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hAdm
  change ErfHeadHasItsMeaning I _ at hE
  change ErfiHeadHasItsMeaning I _ at hEi
  change rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsAwayFromExcludedPointsWithPowers I P
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale, arccoshAtNegativeScale, rubi07_02_06Rule005SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, arccoshNegativeScaleResult, negArccoshScale, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head,
    hE.dom, hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb, hd⟩ := hcs
  change b < 0 at hb
  have hb0 := hb.ne
  have hB := C.root_pos (-b) (show I.lt 0 (-b) from neg_pos.mpr hb)
  have hbn : SquareRootDefinedAndNonzero I (-b) := ⟨hB.1, neg_ne_zero.mpr hb0⟩
  obtain ⟨⟨ha, hr⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_one_add hv.self_of_nhds hd ha
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, ∀ v, θ v = I.fn .arccosh (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.linear_in_angle_ne_zero C hb0 (one_ne_zero) hr
  have c1 := S.rootDefined_and_root_ne_zero (S.mul C.two_pos hbn).1
  have c2 := S.rootDefined_and_root_ne_zero hbn
  simp only [← mul_neg] at c1 ⊢
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  have hπ : 0 ≤ I.pi * 2⁻¹ := (show 0 < I.pi * 2⁻¹ from mul_pos Real.pi_pos (by norm_num)).le
  have hScale : 0 ≤ 2 * -b := mul_nonneg (by norm_num) (neg_pos.mpr hb).le
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact Or.inl c1.2
      | solve | simp [intValue_real_two, hπ, hScale, (neg_pos.mpr hb).le, hb0, hd, c1, c2, c3, hE.dom, hEi.dom]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu
  obtain ⟨e1, e2⟩ := hasDerivAt_erf_and_erfi_negative_linear_root E (show I = arccoshRealInterp E from rfl) hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := hasDerivAt_add_and_sub_erf_terms e1 e2
  have h := H.hasDerivAt_antiderivative_root (g := -2 * d⁻¹) hR
    (hasDerivAt_const_mul_of_factorization (l := -(I.root (-b) 2 * d⁻¹)) e2 (by
      have h5 := c2.2
      field_simp))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  simp only [mul_comm (2 : ℝ)⁻¹]
  have h5 : I.fn .sinh (θ v * 2⁻¹) ^ 2 * (v⁻¹ * d⁻¹) = 2⁻¹ * v := by
    rw [h3]; field_simp
  simp only [← mul_neg, mul_comm (I.root (2 * -b) 2)⁻¹]
  linear_combination (2 * I.root (a + b * θ v) 2) * h5 + v * I.root (a + b * θ v) 2 * C.fn.half

/-- Use real error functions at a negative outer slope without changing the source. -/
def rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale : CalculusRule :=
  arccoshAtNegativeScale rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm false "integration.rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale"

def rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads : List HeadSemantics := rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

theorem rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale_holds_real :
    rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsForAllExponentsWithHeads rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads .real := by
  refine ⟨by simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.erf, Heads.erfi], fun E hAdm => ?_⟩
  let I := arccoshRealInterp E
  let P := PowerExtension.realWithHeads E
  let C : HalfPowerDerivativeLaws I P := HalfPowerDerivativeLaws.real E
  let K : PowerDerivativeLaws I P := PowerDerivativeLaws.realWithHeads E
  let S : RadicandDerivativeLaws I P := RadicandDerivativeLaws.real E
  have hE := ErfHeadHasItsMeaning.real (E := E) (by simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hAdm
  have hEi := ErfiHeadHasItsMeaning.real (E := E) (by simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hAdm
  change ErfHeadHasItsMeaning I _ at hE
  change ErfiHeadHasItsMeaning I _ at hEi
  change rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsAwayFromExcludedPointsWithPowers I P
  intro env hcs t hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale, arccoshAtNegativeScale, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, arccoshNegativeScaleResult, negArccoshScale, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head, hE.dom,
    hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb, hd⟩ := hcs
  change b < 0 at hb
  have hb0 := hb.ne
  have hB := C.root_pos (-b) (show I.lt 0 (-b) from neg_pos.mpr hb)
  have hbn : SquareRootDefinedAndNonzero I (-b) := ⟨hB.1, neg_ne_zero.mpr hb0⟩
  obtain ⟨ha, hr⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_neg_one_add hd ha
  have hv := H.eventually_variable_ne_zero
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, ∀ v, θ v = I.fn .arccosh (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu := H.linear_in_angle_ne_zero C hb0 (one_ne_zero) hr
  have c1 := S.rootDefined_and_root_ne_zero (S.mul C.two_pos hbn).1
  have c2 := S.rootDefined_and_root_ne_zero hbn
  simp only [← mul_neg] at c1 ⊢
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  have hπ : 0 ≤ I.pi * 2⁻¹ := (show 0 < I.pi * 2⁻¹ from mul_pos Real.pi_pos (by norm_num)).le
  have hScale : 0 ≤ 2 * -b := mul_nonneg (by norm_num) (neg_pos.mpr hb).le
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact Or.inl c1.2
      | solve | simp [intValue_real_two, hπ, hScale, (neg_pos.mpr hb).le, hb0, hd, c1, c2, c3, hE.dom, hEi.dom]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr] with v h1 h2 h3
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu
  obtain ⟨e1, e2⟩ := hasDerivAt_erf_and_erfi_negative_linear_root E (show I = arccoshRealInterp E from rfl) hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := hasDerivAt_add_and_sub_erf_terms e1 e2
  have h := H.hasDerivAt_antiderivative_root (g := -2 * d⁻¹) hR
    (hasDerivAt_const_mul_of_factorization (l := -(I.root (-b) 2 * d⁻¹)) e1 (by
      have h5 := c2.2
      field_simp))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  simp only [mul_comm (2 : ℝ)⁻¹]
  have h5 : I.fn .cosh (θ v * 2⁻¹) ^ 2 * (v⁻¹ * d⁻¹) = 2⁻¹ * v := by
    rw [h3]; field_simp
  simp only [← mul_neg, mul_comm (I.root (2 * -b) 2)⁻¹]
  linear_combination (2 * I.root (a + b * θ v) 2) * h5 + v * I.root (a + b * θ v) 2 * C.fn.half

/-- Use real error functions at a negative outer slope without changing the source. -/
def rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale : CalculusRule :=
  arccoshAtNegativeScale rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm true "integration.rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale"

def rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads : List HeadSemantics := rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

theorem rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale_holds_real :
    rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsForAllExponentsWithHeads rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads .real := by
  refine ⟨by simp [rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.erf, Heads.erfi], fun E hAdm => ?_⟩
  let I := arccoshRealInterp E
  let P := PowerExtension.realWithHeads E
  let C : HalfPowerDerivativeLaws I P := HalfPowerDerivativeLaws.real E
  let K : PowerDerivativeLaws I P := PowerDerivativeLaws.realWithHeads E
  let S : RadicandDerivativeLaws I P := RadicandDerivativeLaws.real E
  have hE := ErfHeadHasItsMeaning.real (E := E) (by simp [rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hAdm
  have hEi := ErfiHeadHasItsMeaning.real (E := E) (by simp [rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hAdm
  change ErfHeadHasItsMeaning I _ at hE
  change ErfiHeadHasItsMeaning I _ at hEi
  change rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsAwayFromExcludedPointsWithPowers I P
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale, arccoshAtNegativeScale, rubi07_02_06Rule010OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, arccoshNegativeScaleResult, negArccoshScale, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head,
    hE.dom, hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb, hd⟩ := hcs
  change b < 0 at hb
  have hb0 := hb.ne
  have hB := C.root_pos (-b) (show I.lt 0 (-b) from neg_pos.mpr hb)
  have hbn : SquareRootDefinedAndNonzero I (-b) := ⟨hB.1, neg_ne_zero.mpr hb0⟩
  obtain ⟨⟨⟨ha, hr⟩, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_one_add hv.self_of_nhds hd ha
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, ∀ v, θ v = I.fn .arccosh (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have c1 := S.rootDefined_and_root_ne_zero (S.mul C.two_pos hbn).1
  have c2 := S.rootDefined_and_root_ne_zero hbn
  simp only [← mul_neg] at c1 ⊢
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  have hπ : 0 ≤ I.pi * 2⁻¹ := (show 0 < I.pi * 2⁻¹ from mul_pos Real.pi_pos (by norm_num)).le
  have hScale : 0 ≤ 2 * -b := mul_nonneg (by norm_num) (neg_pos.mpr hb).le
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact Or.inl c1.2
      | solve | simp [intValue_real_two, hπ, hScale, (neg_pos.mpr hb).le, hb0, hd, c1, c2, c3, hE.dom, hEi.dom]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := hasDerivAt_erf_and_erfi_negative_linear_root E (show I = arccoshRealInterp E from rfl) hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := hasDerivAt_add_and_sub_erf_terms e1 e2
  have h := H.hasDerivAt_antiderivative_inv_root C (g := 2 * d⁻¹ * b⁻¹) hr1.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := -(d⁻¹ * (I.root (-b) 2)⁻¹)) e1 (by
      have h5 := c2.2
      have h6 := C.inv.root_sq _ c2.1
      field_simp; rw [h6]))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  ring

/-- Use real error functions at a negative outer slope without changing the source. -/
def rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale : CalculusRule :=
  arccoshAtNegativeScale rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm true "integration.rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale"

def rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads : List HeadSemantics := rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

theorem rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale_holds_real :
    rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsForAllExponentsWithHeads rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads .real := by
  refine ⟨by simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.erf, Heads.erfi], fun E hAdm => ?_⟩
  let I := arccoshRealInterp E
  let P := PowerExtension.realWithHeads E
  let C : HalfPowerDerivativeLaws I P := HalfPowerDerivativeLaws.real E
  let K : PowerDerivativeLaws I P := PowerDerivativeLaws.realWithHeads E
  let S : RadicandDerivativeLaws I P := RadicandDerivativeLaws.real E
  have hE := ErfHeadHasItsMeaning.real (E := E) (by simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hAdm
  have hEi := ErfiHeadHasItsMeaning.real (E := E) (by simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hAdm
  change ErfHeadHasItsMeaning I _ at hE
  change ErfiHeadHasItsMeaning I _ at hEi
  change rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsAwayFromExcludedPointsWithPowers I P
  intro env hcs t hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale, arccoshAtNegativeScale, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, arccoshNegativeScaleResult, negArccoshScale, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head, hE.dom,
    hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb, hd⟩ := hcs
  change b < 0 at hb
  have hb0 := hb.ne
  have hB := C.root_pos (-b) (show I.lt 0 (-b) from neg_pos.mpr hb)
  have hbn : SquareRootDefinedAndNonzero I (-b) := ⟨hB.1, neg_ne_zero.mpr hb0⟩
  obtain ⟨⟨ha, hr⟩, hi⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_neg_one_add hd ha
  have hv := H.eventually_variable_ne_zero
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, ∀ v, θ v = I.fn .arccosh (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hr1 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hr, hr1] with v h1 h2 h0
    have := C.inv.root_sq _ h1
    rw [h0] at this
    exact h2 (h0 ▸ (pow_eq_zero_iff two_ne_zero).1 this)
  have c1 := S.rootDefined_and_root_ne_zero (S.mul C.two_pos hbn).1
  have c2 := S.rootDefined_and_root_ne_zero hbn
  simp only [← mul_neg] at c1 ⊢
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  have hπ : 0 ≤ I.pi * 2⁻¹ := (show 0 < I.pi * 2⁻¹ from mul_pos Real.pi_pos (by norm_num)).le
  have hScale : 0 ≤ 2 * -b := mul_nonneg (by norm_num) (neg_pos.mpr hb).le
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact Or.inl c1.2
      | solve | simp [intValue_real_two, hπ, hScale, (neg_pos.mpr hb).le, hb0, hd, c1, c2, c3, hE.dom, hEi.dom]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1] with v h1 h2 h3 h4
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := hasDerivAt_erf_and_erfi_negative_linear_root E (show I = arccoshRealInterp E from rfl) hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := hasDerivAt_add_and_sub_erf_terms e1 e2
  have h := H.hasDerivAt_antiderivative_inv_root C (g := 2 * d⁻¹ * b⁻¹) hr1.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := -(d⁻¹ * (I.root (-b) 2)⁻¹)) e2 (by
      have h5 := c2.2
      have h6 := C.inv.root_sq _ c2.1
      field_simp; rw [h6]))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv] with v h3 h4
  ring

/-- Use real error functions at a negative outer slope without changing the source. -/
def rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale : CalculusRule :=
  arccoshAtNegativeScale rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm false "integration.rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale"

def rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads : List HeadSemantics := rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

theorem rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale_holds_real :
    rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsForAllExponentsWithHeads rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads .real := by
  refine ⟨by simp [rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.erf, Heads.erfi], fun E hAdm => ?_⟩
  let I := arccoshRealInterp E
  let P := PowerExtension.realWithHeads E
  let C : HalfPowerDerivativeLaws I P := HalfPowerDerivativeLaws.real E
  let K : PowerDerivativeLaws I P := PowerDerivativeLaws.realWithHeads E
  let S : RadicandDerivativeLaws I P := RadicandDerivativeLaws.real E
  have hE := ErfHeadHasItsMeaning.real (E := E) (by simp [rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hAdm
  have hEi := ErfiHeadHasItsMeaning.real (E := E) (by simp [rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hAdm
  change ErfHeadHasItsMeaning I _ at hE
  change ErfiHeadHasItsMeaning I _ at hEi
  change rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsAwayFromExcludedPointsWithPowers I P
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale, arccoshAtNegativeScale, rubi07_02_06Rule012OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm, arccoshNegativeScaleResult, negArccoshScale, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head,
    hE.dom, hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, I.toInt?_eq, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb, hd⟩ := hcs
  change b < 0 at hb
  have hb0 := hb.ne
  have hB := C.root_pos (-b) (show I.lt 0 (-b) from neg_pos.mpr hb)
  have hbn : SquareRootDefinedAndNonzero I (-b) := ⟨hB.1, neg_ne_zero.mpr hb0⟩
  obtain ⟨⟨⟨ha, hp⟩, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_one_add hv.self_of_nhds hd ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccosh (r₁ := d * v ^ 2) (r₂ := 2 + d * v ^ 2) h (by ring) (by ring)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, ∀ v, θ v = I.fn .arccosh (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne_zero h1 h2
  have c1 := S.rootDefined_and_root_ne_zero (S.mul C.two_pos hbn).1
  have c2 := S.rootDefined_and_root_ne_zero hbn
  simp only [← mul_neg] at c1 ⊢
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  have hπ : 0 ≤ I.pi * 2⁻¹ := (show 0 < I.pi * 2⁻¹ from mul_pos Real.pi_pos (by norm_num)).le
  have hScale : 0 ≤ 2 * -b := mul_nonneg (by norm_num) (neg_pos.mpr hb).le
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact Or.inl c1.2
      | solve | simp [intValue_real_two, hπ, hScale, (neg_pos.mpr hb).le, hb0, hd, c1, c2, c3]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := hasDerivAt_erf_and_erfi_negative_linear_root E (show I = arccoshRealInterp E from rfl) hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := hasDerivAt_add_and_sub_erf_terms e1 e2
  have h := H.hasDerivAt_antiderivative_inv_three_halves C (g := 2 * d⁻¹ * (b⁻¹ * b⁻¹)) (h := -(2 * d⁻¹ * b⁻¹)) hb0
      hr.self_of_nhds hu.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := d⁻¹ * (-b * I.root (-b) 2)⁻¹) e2 (by
      have h5 := c2.2
      have h6 := C.inv.root_sq _ c2.1
      field_simp; rw [h6]))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq] with v h3 h4 h5
  linear_combination -((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h5.2.2.2.2

/-- Use real error functions at a negative outer slope without changing the source. -/
def rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale : CalculusRule :=
  arccoshAtNegativeScale rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm false "integration.rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale"

def rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads : List HeadSemantics := rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads

theorem rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale_holds_real :
    rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsForAllExponentsWithHeads rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads .real := by
  refine ⟨by simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.erf, Heads.erfi], fun E hAdm => ?_⟩
  let I := arccoshRealInterp E
  let P := PowerExtension.realWithHeads E
  let C : HalfPowerDerivativeLaws I P := HalfPowerDerivativeLaws.real E
  let K : PowerDerivativeLaws I P := PowerDerivativeLaws.realWithHeads E
  let S : RadicandDerivativeLaws I P := RadicandDerivativeLaws.real E
  have hE := ErfHeadHasItsMeaning.real (E := E) (by simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hAdm
  have hEi := ErfiHeadHasItsMeaning.real (E := E) (by simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads]) hAdm
  change ErfHeadHasItsMeaning I _ at hE
  change ErfiHeadHasItsMeaning I _ at hEi
  change rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsAwayFromExcludedPointsWithPowers I P
  intro env hcs t hF
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale, arccoshAtNegativeScale, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm, arccoshNegativeScaleResult, negArccoshScale, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head, hE.dom,
    hEi.head, hEi.dom, C.fn.sinh_def, C.fn.cosh_def, I.toInt?_eq, h02, K.pow_neg_one,
    K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb, hd⟩ := hcs
  change b < 0 at hb
  have hb0 := hb.ne
  have hB := C.root_pos (-b) (show I.lt 0 (-b) from neg_pos.mpr hb)
  have hbn : SquareRootDefinedAndNonzero I (-b) := ⟨hB.1, neg_ne_zero.mpr hb0⟩
  obtain ⟨⟨ha, hp⟩, hi⟩ := hF
  have H := C.halfAnglePairLaws_arccosh_neg_one_add hd ha
  have hv := H.eventually_variable_ne_zero
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccosh (r₁ := -2 + d * v ^ 2) (r₂ := d * v ^ 2) h (by ring) (by ring)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, ∀ v, θ v = I.fn .arccosh (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have hu : ∀ᶠ v in 𝓝 t, a + b * θ v ≠ 0 := by
    filter_upwards [hp, hi] with v h1 h2 h0
    refine h2.elim (fun h => h ?_) fun h => K.ne_zero _ _ h ?_ <;>
      rw [(C.three_half _ (h1.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)).2, h0, zero_mul]
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have hr1 : ∀ᶠ v in 𝓝 t, I.root (a + b * θ v) 2 ≠ 0 := by
    filter_upwards [hr, hu] with v h1 h2 using C.inv.root_ne_zero h1 h2
  have c1 := S.rootDefined_and_root_ne_zero (S.mul C.two_pos hbn).1
  have c2 := S.rootDefined_and_root_ne_zero hbn
  simp only [← mul_neg] at c1 ⊢
  have c3 := C.root_pos _ (C.pos.mul _ _ C.pi_pos (C.pos.inv _ C.two_pos))
  have hπ : 0 ≤ I.pi * 2⁻¹ := (show 0 < I.pi * 2⁻¹ from mul_pos Real.pi_pos (by norm_num)).le
  have hScale : 0 ≤ 2 * -b := mul_nonneg (by norm_num) (neg_pos.mpr hb).le
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact Or.inl c1.2
      | solve | simp [intValue_real_two, hπ, hScale, (neg_pos.mpr hb).le, hb0, hd, c1, c2, c3]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hr, hr1, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  have hR := H.hasDerivAt_root_linear (a := a) (b := b) C hr.self_of_nhds hu.self_of_nhds
  obtain ⟨e1, e2⟩ := hasDerivAt_erf_and_erfi_negative_linear_root E (show I = arccoshRealInterp E from rfl) hE hEi hb hR (C.inv.root_sq _ hr.self_of_nhds)
  obtain ⟨e1, e2⟩ := hasDerivAt_add_and_sub_erf_terms e1 e2
  have h := H.hasDerivAt_antiderivative_inv_three_halves C (g := 2 * d⁻¹ * (b⁻¹ * b⁻¹)) (h := -(2 * d⁻¹ * b⁻¹)) hb0
      hr.self_of_nhds hu.self_of_nhds
    (hasDerivAt_const_mul_of_factorization (l := d⁻¹ * (-b * I.root (-b) 2)⁻¹) e1 (by
      have h5 := c2.2
      have h6 := C.inv.root_sq _ c2.1
      field_simp; rw [h6]))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq] with v h3 h4 h5
  linear_combination -((I.root (a + b * θ v) 2)⁻¹ * (v⁻¹ * (d⁻¹ * b⁻¹))) * h5.2.2.2.2

private def negativeShiftWitness (s : String) : ℝ :=
  if s = "a" then Real.arcosh 2 + 1 else if s = "b" then -1 else 3

private theorem negative_shift_witness_near_one : ∀ᶠ v : ℝ in 𝓝 1,
    1 ≤ -1 + 3 * v ^ 2 ∧ 0 < Real.arcosh 2 + 1 - Real.arcosh (-1 + 3 * v ^ 2) := by
  have hP : Continuous (fun v : ℝ => -1 + 3 * v ^ 2) := by fun_prop
  have hA : 1 < (-1 + 3 * (1 : ℝ) ^ 2) := by norm_num
  have hC := Real.continuousOn_arcosh.continuousAt (Ici_mem_nhds hA)
  have hQ := hC.comp (x := (1 : ℝ)) hP.continuousAt
  have hB : Real.arcosh (-1 + 3 * (1 : ℝ) ^ 2) < Real.arcosh 2 + 1 := by norm_num
  filter_upwards [hP.continuousAt.eventually (lt_mem_nhds hA), hQ.eventually (gt_mem_nhds hB)] with v hv hu
  exact ⟨hv.le, sub_pos.mpr hu⟩

local macro "arccosh_coverage_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| real_defined [$ts,*, CoverageReading.real, CoverageReading.SourceAt, CoverageReading.AppliesAt,
    arccoshAtNegativeScale, undefinedAtZerosOf, undefinedOnBranchCutsOf, Function.update,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    intValue_real_two, intValue_real_neg_one, Real.rpow_neg_one, Real.rpow_two, ← sub_eq_add_neg] $[$l]?)

/-- Both signs of the nonzero slope are covered on the written real source. -/
theorem rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm_covered_by_variants_real :
    rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.CoveredByVariants rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.1 hv
      exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale_holds_real.1
    refine ⟨E, negativeShiftWitness, 1, hE, ?_, ?_⟩
    · arccosh_coverage_simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, negativeShiftWitness]
    · filter_upwards [negative_shift_witness_near_one] with v ⟨hA, hU⟩
      arccosh_coverage_simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, negativeShiftWitness, hA, hU.le, hU,
        (Real.sqrt_pos.2 hU).ne', Real.rpow_pos_of_pos hU]
  · intro E hE env t hs
    have hb : env "b" ≠ 0 := by
      have h := hs.1 (.ne (.var "b") (.int 0)) (by simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm])
      arccosh_coverage_simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm] at h
      exact h
    have hd : env "d" ≠ 0 := by
      have h := hs.1 (.ne (.var "d") (.int 0)) (by simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm])
      arccosh_coverage_simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm] at h
      exact h
    rcases lt_or_gt_of_ne hb with hn | hp
    · refine ⟨rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale, by simp, ?_, ?_⟩
      · arccosh_coverage_simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale, rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, hn, hd]
      · exact hs.2
    · refine ⟨rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, by simp, ?_, ?_⟩
      · arccosh_coverage_simp [rubi07_02_06Rule006SqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, hp.ne', hd, hp.le, (Real.sqrt_pos.2 hp).ne']
      · exact hs.2

/-- Both signs of the nonzero slope are covered on the written real source. -/
theorem rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm_covered_by_variants_real :
    rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.CoveredByVariants rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm.heads [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.1 hv
      exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale_holds_real.1
    refine ⟨E, negativeShiftWitness, 1, hE, ?_, ?_⟩
    · arccosh_coverage_simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, negativeShiftWitness]
    · filter_upwards [negative_shift_witness_near_one] with v ⟨hA, hU⟩
      arccosh_coverage_simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, negativeShiftWitness, hA, hU.le, hU,
        (Real.sqrt_pos.2 hU).ne', Real.rpow_pos_of_pos hU]
  · intro E hE env t hs
    have hb : env "b" ≠ 0 := by
      have h := hs.1 (.ne (.var "b") (.int 0)) (by simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm])
      arccosh_coverage_simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm] at h
      exact h
    have hd : env "d" ≠ 0 := by
      have h := hs.1 (.ne (.var "d") (.int 0)) (by simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm])
      arccosh_coverage_simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm] at h
      exact h
    rcases lt_or_gt_of_ne hb with hn | hp
    · refine ⟨rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale, by simp, ?_, ?_⟩
      · arccosh_coverage_simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale, rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedForm, hn, hd]
      · exact hs.2
    · refine ⟨rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, by simp, ?_, ?_⟩
      · arccosh_coverage_simp [rubi07_02_06Rule011OneOverSqrtOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, hp.ne', hd, hp.le, (Real.sqrt_pos.2 hp).ne']
      · exact hs.2

/-- Both signs of the nonzero slope are covered on the written real source. -/
theorem rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm_covered_by_variants_real :
    rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.CoveredByVariants rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm.heads [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨rfl, rfl, rfl⟩
    · obtain rfl := List.mem_singleton.1 hv
      exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale_holds_real.1
    refine ⟨E, negativeShiftWitness, 1, hE, ?_, ?_⟩
    · arccosh_coverage_simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm, negativeShiftWitness]
    · filter_upwards [negative_shift_witness_near_one] with v ⟨hA, hU⟩
      have hpow := (Real.rpow_pos_of_pos hU (3/2 : ℝ)).ne'
      arccosh_coverage_simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm, negativeShiftWitness, hA, hU.le, hU,
        (Real.sqrt_pos.2 hU).ne', Real.rpow_pos_of_pos hU]
  · intro E hE env t hs
    have hb : env "b" ≠ 0 := by
      have h := hs.1 (.ne (.var "b") (.int 0)) (by simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm])
      arccosh_coverage_simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm] at h
      exact h
    have hd : env "d" ≠ 0 := by
      have h := hs.1 (.ne (.var "d") (.int 0)) (by simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm])
      arccosh_coverage_simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm] at h
      exact h
    rcases lt_or_gt_of_ne hb with hn | hp
    · refine ⟨rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale, by simp, ?_, ?_⟩
      · arccosh_coverage_simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormWithNegativeRealScale, rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedForm, hn, hd]
      · exact hs.2
    · refine ⟨rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, by simp, ?_, ?_⟩
      · arccosh_coverage_simp [rubi07_02_06Rule013OneOverThreeHalvesPowerOfLinearInArccoshOfQuadraticBinomialClosedFormNondegenerate, hp.ne', hd, hp.le, (Real.sqrt_pos.2 hp).ne']
      · exact hs.2

end OSR.Rubi
