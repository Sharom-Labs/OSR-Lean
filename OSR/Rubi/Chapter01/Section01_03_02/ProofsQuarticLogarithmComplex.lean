module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.ProofsQuarticLogarithmReal
public import OSR.Toolkit.QuarticLogarithmComplex
import OSR.FractionalPower.LiteralPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Complex forms for Rubi 1.3.2 #15 -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

attribute [local simp] intValue_complex_neg_one intValue_complex_two intValue_complex_three
  intValue_complex_four intValue_complex_five intValue_complex_six intValue_complex_eight

local notation "quarticRule" => rubi01_03_02Rule015XOverSqrtQuarticClosedForm

def quarticComplexRadicandExpr : Expr :=
  let x := Expr.var "x"
  let mul := Expr.app2 .mul
  let add := Expr.app2 .add
  add (add (add (.var "a") (mul (.var "b") x)) (mul (.var "c") (.pow x (.int 2))))
    (mul (.var "e") (.pow x (.int 4)))

def quarticComplexRootExpr : Expr :=
  .app2 .root quarticComplexRadicandExpr (.int 2)

def quarticComplexScaleExpr : Expr :=
  .app2 .mul (.pow quarticLogScaleExpr (.int 2)) (.app1 .exp (.app2 .div (.app1 .ln (.var "e")) (.int 2)))

def quarticComplexFactorExpr (σ : ℤ) : Expr :=
  let t := Expr.app2 .div (.var "x") quarticLogScaleExpr
  .app2 .mul (.int σ) (.app2 .add (quarticLogAExpr t) (.app2 .mul (quarticLogBExpr t)
    (.app2 .div quarticComplexRootExpr quarticComplexScaleExpr)))

def quarticComplexResult (σ : ℤ) : Expr :=
  .app2 .div (.app2 .mul (.pow quarticLogScaleExpr (.int 2)) (.app1 .ln (quarticComplexFactorExpr σ)))
    (.app2 .mul (.int 8) quarticComplexScaleExpr)

/-- Use the root of the actual radicand, and take the logarithm of `L` off its cut. -/
def rubi01_03_02Rule015XOverSqrtQuarticClosedFormComplexForm : CalculusRule := { quarticRule with
  id := "integration.rubi01_03_02Rule015XOverSqrtQuarticClosedFormComplexForm"
  result := quarticComplexResult 1
  offCutComplex := [quarticComplexFactorExpr 1]
  description := "Quartic radical: complex logarithm of the normalized factor" }

/-- The complementary chart takes the logarithm of `−L` off its cut. -/
def rubi01_03_02Rule015XOverSqrtQuarticClosedFormNegativeComplexForm : CalculusRule := { quarticRule with
  id := "integration.rubi01_03_02Rule015XOverSqrtQuarticClosedFormNegativeComplexForm"
  result := quarticComplexResult (-1)
  offCutComplex := [quarticComplexFactorExpr (-1)]
  description := "Quartic radical: complex logarithm of the negative normalized factor" }

def quarticComplexR (env : String → ℂ) : ℂ := 5 * env "b" / (48 * env "c")
def quarticComplexK (env : String → ℂ) : ℂ := quarticComplexR env ^ 2 * quarticLogConstantRoot (env "e")
def quarticComplexF (env : String → ℂ) (x : ℂ) : ℂ := env "a" + env "b" * x + env "c" * x ^ 2 + env "e" * x ^ 4

private theorem quartic_complex_conditions (E : HeadInterpretation ℂ) (env : String → ℂ)
    (h : ∀ c ∈ (quarticRule).conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) :
    env "c" ≠ 0 ∧ env "e" ≠ 0 ∧ quarticComplexR env ≠ 0 ∧ quarticComplexK env ≠ 0 ∧
      ∀ x, quarticComplexF env x = quarticLogRadicand (quarticComplexK env) (quarticComplexR env) x := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have h2 z : (PowerExtension.complexWithHeads E).pow z 2 = z ^ (2 : ℕ) := by convert K.pow_int z 2 using 1; norm_num
  have h3 z : (PowerExtension.complexWithHeads E).pow z 3 = z ^ (3 : ℕ) := by convert K.pow_int z 3 using 1; norm_num
  simp only [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true] at h
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, Expr.closed, h2, h3] at h
  obtain ⟨hae, hbce, _, hb, hc, he⟩ := h
  obtain ⟨hr, hnr⟩ := quartic_log_normalize hb hc he hae (by linear_combination hbce)
  refine ⟨hc, he, hr, mul_ne_zero (pow_ne_zero _ hr) (quarticLogConstantRoot_ne_zero _), fun x => ?_⟩
  unfold quarticComplexF quarticLogRadicand quarticComplexK
  rw [hnr x, mul_pow, quarticLogConstantRoot_sq he, show (quarticComplexR env ^ 2) ^ 2 = quarticComplexR env ^ 4 by ring]
  unfold quarticComplexR
  ring

private theorem quartic_complex_body_domain (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ) :
    DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticRule).body ↔ quarticComplexF env x ∈ Complex.slitPlane := by
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _
    (e := (quarticRule).body) rfl).2.1]
  simp [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, Defined, eval, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, zpow_natCast, Function.update, quarticComplexF, intValue_complex_two,
    complex_sqrt_eq_zero, fun h : _ ∈ Complex.slitPlane => Complex.slitPlane_ne_zero h]
  exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, Complex.slitPlane_ne_zero h⟩⟩

private theorem quartic_complex_body_eval (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ) :
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticRule).body = x / ComplexFunctions.sqrt (quarticComplexF env x) := by
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _
    (e := (quarticRule).body) rfl).1.1]
  simp [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, eval, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, zpow_natCast, Function.update, quarticComplexF, div_eq_mul_inv]

private theorem quartic_complex_factor_eval (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ) (σ : ℤ)
    (hn : quarticComplexF env x = quarticLogRadicand (quarticComplexK env) (quarticComplexR env) x) :
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticComplexFactorExpr σ) =
      (σ : ℂ) * quarticLogFactor (quarticComplexK env) (quarticComplexR env) x := by
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _
    (e := quarticComplexFactorExpr σ) rfl).1.1]
  rw [quarticLogFactor, ← hn]
  simp [quarticComplexFactorExpr, quarticComplexScaleExpr, quarticComplexRootExpr, quarticComplexRadicandExpr,
    quarticLogScaleExpr, quarticLogAExpr, quarticLogBExpr, eval, zpow_natCast, Function.update,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, quarticComplexF,
    quarticComplexK, quarticComplexR, quarticLogConstantRoot, quarticLogA, quarticLogB]

private theorem quartic_complex_factor_domain (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ) (σ : ℤ)
    (hc : env "c" ≠ 0) (he : env "e" ≠ 0) (hr : quarticComplexR env ≠ 0) (hk : quarticComplexK env ≠ 0)
    (hx : quarticComplexF env x ∈ Complex.slitPlane) :
    DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticComplexFactorExpr σ) := by
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _
    (e := quarticComplexFactorExpr σ) rfl).2.1]
  simp only [quarticComplexF, quarticComplexK, quarticComplexR, quarticLogConstantRoot] at hr hk hx
  simp [quarticComplexFactorExpr, quarticComplexScaleExpr, quarticComplexRootExpr, quarticComplexRadicandExpr,
    quarticLogScaleExpr, quarticLogAExpr, quarticLogBExpr, Defined, eval, zpow_natCast, Function.update,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hc, he, hr, hk, hx]

private theorem quartic_complex_result_eval (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ) (σ : ℤ)
    (hn : quarticComplexF env x = quarticLogRadicand (quarticComplexK env) (quarticComplexR env) x) :
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticComplexResult σ) =
      quarticComplexR env ^ 2 * Complex.log ((σ : ℂ) * quarticLogFactor (quarticComplexK env) (quarticComplexR env) x) /
        (8 * quarticComplexK env) := by
  have h := quartic_complex_factor_eval E env x σ hn
  rw [← h, (evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _
    (e := quarticComplexResult σ) rfl).1.1,
    (evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _
    (e := quarticComplexFactorExpr σ) rfl).1.1]
  simp [quarticComplexResult, quarticComplexScaleExpr, quarticLogScaleExpr, eval, zpow_natCast, Function.update,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, quarticComplexK, quarticComplexR, quarticLogConstantRoot]

private theorem quartic_complex_result_domain (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ) (σ : ℤ)
    (hc : env "c" ≠ 0) (he : env "e" ≠ 0) (hk : quarticComplexK env ≠ 0)
    (hf : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticComplexFactorExpr σ))
    (hL : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticComplexFactorExpr σ) ≠ 0) :
    DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticComplexResult σ) := by
  let K := PowerDerivativeLaws.complexWithHeads E
  have hl := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K (Function.update env "x" x)
    (e := quarticComplexFactorExpr σ) rfl
  rw [hl.1.1] at hL
  rw [hl.2.1] at hf
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _
    (e := quarticComplexResult σ) rfl).2.1]
  simp only [quarticComplexK, quarticComplexR, quarticLogConstantRoot] at hk
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hf hL
  simp [quarticComplexResult, quarticComplexScaleExpr, quarticLogScaleExpr, Defined, eval, zpow_natCast, Function.update,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hc, he, hf, hL, hk]

private theorem quartic_complex_cuts_thin (E : HeadInterpretation ℂ) (σ : ℤ) (hσ : (σ : ℂ) ≠ 0) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      (quarticRule).conditions (quarticRule).body [quarticComplexFactorExpr σ] := by
  refine branchCutsAreThin_of_frequently_nonzero_derivative fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨hc, he, hr, hk, hn⟩ := quartic_complex_conditions E env hcs
  have hF' := hF.mono fun w hw => (quartic_complex_body_domain E env w).1 hw
  have hd := hF'.mono fun w hw => quartic_complex_factor_domain E env w σ hc he hr hk hw
  have hd' (w : ℂ) (hw : quarticComplexF env w ∈ Complex.slitPlane) :=
    (hasDerivAt_quarticLogFactor hk hr ((hn w) ▸ hw)).const_mul (σ : ℂ)
  have hcont : ∀ᶠ w in 𝓝 t, ContinuousAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) (quarticComplexFactorExpr σ)) w := by
    simp only [quartic_complex_factor_eval E env _ _ (hn _)]
    exact hF'.mono fun w hw => (hd' w hw).continuousAt
  have h0 : ∀ᶠ w in 𝓝[≠] t, w ≠ 0 := by
    rcases eq_or_ne t 0 with rfl | ht
    · exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds ht)
  refine Frequently.filter_mono ?_ (nhdsWithin_le_nhds : 𝓝[≠] t ≤ 𝓝 t)
  apply Filter.Eventually.frequently
  filter_upwards [h0, nhdsWithin_le_nhds hF', nhdsWithin_le_nhds (eventually_eventually_nhds.2 hd),
    nhdsWithin_le_nhds (eventually_eventually_nhds.2 hcont)] with w hw hwF hwd hwcont
  refine ⟨hwd, hwcont, (σ : ℂ) * (8 * quarticComplexK env * (w / quarticComplexR env) /
    (quarticComplexR env * ComplexFunctions.sqrt (quarticLogRadicand (quarticComplexK env) (quarticComplexR env) w)) *
    quarticLogFactor (quarticComplexK env) (quarticComplexR env) w), ?_, ?_⟩
  · have hs := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero ((hn w) ▸ hwF))
    exact mul_ne_zero hσ (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk) (div_ne_zero hw hr))
      (mul_ne_zero hr hs)) (quarticLogFactor_ne_zero hk))
  · simpa only [quartic_complex_factor_eval E env _ _ (hn _)] using hd' w hwF

private theorem quartic_complex_chart (E : HeadInterpretation ℂ) (σ : ℤ) :
    AntiderivativeHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" (quarticRule).conditions
      (undefinedOnBranchCutsOf (quarticRule).body [quarticComplexFactorExpr σ]) (quarticComplexResult σ) := by
  intro env hcs t ht
  obtain ⟨hc, he, hr, hk, hn⟩ := quartic_complex_conditions E env hcs
  have hF := ht.mono fun w hw => (quartic_complex_body_domain E env w).1
    ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).1
  have hC := ht.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).2 _ (List.mem_singleton_self _)
  refine ⟨?_, ?_⟩
  · filter_upwards [hC] with w hw
    exact quartic_complex_result_domain E env w σ hc he hk hw.1 (Complex.slitPlane_ne_zero hw.2)
  · simp only [evalWithPowers_undefinedOnBranchCutsOf, quartic_complex_body_eval, quartic_complex_result_eval E env _ _ (hn _)]
    rw [hn t]
    apply hasDerivAt_quartic_log_complex hk hr (hn t ▸ hF.self_of_nhds)
    rw [← quartic_complex_factor_eval E env t σ (hn t)]
    exact hC.self_of_nhds.2

def rubi01_03_02Rule015XOverSqrtQuarticClosedFormComplexForm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule015XOverSqrtQuarticClosedFormComplexForm_holds_complex :
    rubi01_03_02Rule015XOverSqrtQuarticClosedFormComplexForm.HoldsForAllExponentsWithHeads
      rubi01_03_02Rule015XOverSqrtQuarticClosedFormComplexForm.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi01_03_02Rule015XOverSqrtQuarticClosedFormComplexForm.heads, AllHeadsHaveMeaning], fun E _ => ⟨quartic_complex_cuts_thin E 1 (by norm_num), quartic_complex_chart E 1⟩⟩

def rubi01_03_02Rule015XOverSqrtQuarticClosedFormNegativeComplexForm.heads : List HeadSemantics := []

theorem rubi01_03_02Rule015XOverSqrtQuarticClosedFormNegativeComplexForm_holds_complex :
    rubi01_03_02Rule015XOverSqrtQuarticClosedFormNegativeComplexForm.HoldsForAllExponentsWithHeads
      rubi01_03_02Rule015XOverSqrtQuarticClosedFormNegativeComplexForm.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi01_03_02Rule015XOverSqrtQuarticClosedFormNegativeComplexForm.heads, AllHeadsHaveMeaning], fun E _ => ⟨quartic_complex_cuts_thin E (-1) (by norm_num), quartic_complex_chart E (-1)⟩⟩

/-- The two logarithm charts together cover the entire domain of the original integrand. -/
theorem quartic_log_complex_charts_cover (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hcs : ∀ c ∈ (quarticRule).conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c) (x : ℂ) :
    let L := fun σ => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (quarticComplexFactorExpr σ)
    L 1 ∈ Complex.slitPlane ∨ L (-1) ∈ Complex.slitPlane := by
  obtain ⟨_, _, _, hk, hn⟩ := quartic_complex_conditions E env hcs
  simpa only [quartic_complex_factor_eval E env x _ (hn x), Int.cast_one, Int.cast_neg, one_mul, neg_mul] using
    Complex.mem_slitPlane_or_neg_mem_slitPlane (quarticLogFactor_ne_zero (r := quarticComplexR env) (x := x) hk)

private def quarticComplexSample (s : String) : ℂ :=
  if s = "a" then 71 else if s = "b" then 96 else if s = "c" then -10 else -1

private theorem quartic_complex_sample (E : HeadInterpretation ℂ) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ env : String → ℂ, (∀ c ∈ (quarticRule).conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c) ∧
    ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (undefinedOnBranchCutsOf (quarticRule).body [quarticComplexFactorExpr σ]) := by
  have hcs : ∀ c ∈ (quarticRule).conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) quarticComplexSample c := by
    norm_num [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, quarticComplexSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      Complex.cpow_ofNat]
  refine ⟨quarticComplexSample, hcs, ?_⟩
  obtain ⟨hc, he, hr, hk, hn⟩ := quartic_complex_conditions E quarticComplexSample hcs
  have hF : quarticComplexF quarticComplexSample 1 = 156 := by norm_num [quarticComplexF, quarticComplexSample]
  have hs : quarticComplexF quarticComplexSample 1 ∈ Complex.slitPlane := by
    rw [hF]
    exact Or.inl (by norm_num)
  have hnearF : ∀ᶠ x in 𝓝 1, quarticComplexF quarticComplexSample x ∈ Complex.slitPlane :=
    (show ContinuousAt (quarticComplexF quarticComplexSample) 1 from by unfold quarticComplexF; fun_prop)
      (Complex.isOpen_slitPlane.mem_nhds hs)
  have hR : quarticComplexR quarticComplexSample = -1 := by norm_num [quarticComplexR, quarticComplexSample]
  have hK : quarticComplexK quarticComplexSample = Complex.I := by
    rw [quarticComplexK, hR, quarticLogConstantRoot]
    norm_num [quarticComplexSample, Complex.log_neg_one, show (Real.pi : ℂ) * Complex.I / 2 = (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hval : quarticLogFactor (quarticComplexK quarticComplexSample) (quarticComplexR quarticComplexSample) 1 =
      11664 + 216 * ((Real.sqrt 156 : ℝ) : ℂ) * (-Complex.I) := by
    rw [quarticLogFactor, ← hn, hF, hK, hR, show (156 : ℂ) = ((156 : ℝ) : ℂ) by norm_num,
      complex_sqrt_ofReal (by norm_num)]
    norm_num [quarticLogA, quarticLogB, div_eq_mul_inv, Complex.inv_I]
    ring
  have hL : (σ : ℂ) * quarticLogFactor (quarticComplexK quarticComplexSample) (quarticComplexR quarticComplexSample) 1 ∈
      Complex.slitPlane := by
    rw [hval]
    rcases hσ with rfl | rfl <;> apply Or.inr <;>
      norm_num [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re]
  have hcL := ((hasDerivAt_quarticLogFactor hk hr (hn 1 ▸ hs)).const_mul (σ : ℂ)).continuousAt
  have hnearL := hcL (Complex.isOpen_slitPlane.mem_nhds hL)
  filter_upwards [hnearF, hnearL] with w hw hwL
  exact (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2
    ⟨(quartic_complex_body_domain E _ w).2 hw, by
      simp only [List.mem_singleton, forall_eq]
      exact ⟨quartic_complex_factor_domain E _ w σ hc he hr hk hw,
        (quartic_complex_factor_eval E _ w σ (hn w)).symm ▸ hwL⟩⟩

/-- The positive logarithm chart applies at the original counterexample. -/
theorem rubi01_03_02Rule015XOverSqrtQuarticClosedFormComplexForm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule015XOverSqrtQuarticClosedFormComplexForm
    ∃ env : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c) ∧
    ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  quartic_complex_sample E 1 (.inl rfl)

/-- The negative logarithm chart also applies at the original counterexample. -/
theorem rubi01_03_02Rule015XOverSqrtQuarticClosedFormNegativeComplexForm_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_02Rule015XOverSqrtQuarticClosedFormNegativeComplexForm
    ∃ env : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c) ∧
    ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  quartic_complex_sample E (-1) (.inr rfl)

end OSR.Rubi
