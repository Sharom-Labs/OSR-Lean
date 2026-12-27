module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_02.StatedRules005To013
public import OSR.Toolkit.EllipticArc
public import OSR.Toolkit.ReadsDerivative
import Mathlib.LinearAlgebra.FreeModule.PID
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticCubic
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.PiecewiseLinear
import OSR.Toolkit.PiecewiseLinearRoots

@[expose] public section
noncomputable section

/-! # Rubi section 9.2: roots of piecewise linear functions

`1/(u √v)` and `1/(√u √v)` for piecewise linear `u` and `v` (rules #5, #6, #9, and #10 of the
list).  Rule #6 is proved over ℂ only: over ℝ its `arctanh` has no value where
`v > (u' v - v' u)/u'`. -/

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning)
    (hA : I.ext.GivesMeaning Heads.differByPositiveReal.sym Heads.differByPositiveRealMeaning)
    (hlt : ∀ r : ℝ, 0 < r → I.lt 0 (r : 𝕜))
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ y in 𝓝 t, DefinedWithPowers I P (Function.update env "x" y) rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.body)
    (hg : ∀ᶠ y in 𝓝 t, ∀ z : 𝕜, 1 + 1 * z ^ 2 =
        evalWithPowers I P (Function.update env "x" y) (rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.offCutComplex.headD (.int 0)) →
        I.arctanDefined z ∧ HasDerivAt I.arctan (1 + 1 * z ^ 2)⁻¹ z) :
    (∀ᶠ y in 𝓝 t, DefinedWithPowers I P (Function.update env "x" y) rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.result) ∧
      HasDerivAt (fun y => evalWithPowers I P (Function.update env "x" y) rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.body) t := by
  simp only [rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm, List.headD_cons, ConditionHoldsWithPowers, Expr.closed, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined,
    DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF hg ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, -, c3⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have hF0 : ∀ᶠ y in 𝓝 t, I.ext.fn "u" [y] ≠ 0 ∧ SquareRootDefinedAndNonzero I (I.ext.fn "v" [y]) := hF.mono fun y hy => by
    have h := K.ne_zero_of_ne_zero_or_powDefined_neg_one hy.2
    exact ⟨left_ne_zero_of_mul h, .of_root_ne_zero R hy.1.2.2 (right_ne_zero_of_mul h)⟩
  obtain ⟨r, r0, hr⟩ := c3 t (by
    obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
    obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
    simp only [e1]
    tauto) trivial
  simp only [hu.self_of_nhds.2.1, hv.self_of_nhds.2.1] at hr
  have hκ : ∀ᶠ y in 𝓝 t, (b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y]) * a⁻¹ = (r : 𝕜) :=
    hk.mono fun y hy => by rw [hy, hr, zero_add]
  obtain ⟨d1, n1⟩ := R.pos _ (hlt r r0)
  have q0 := R.root_ne_zero d1 n1
  have hq := R.sq _ d1
  have hz : ∀ᶠ y in 𝓝 t, I.arctanDefined (I.root (I.ext.fn "v" [y]) 2 * (I.root (r : 𝕜) 2)⁻¹) ∧
      HasDerivAt I.arctan (1 + 1 * (I.root (I.ext.fn "v" [y]) 2 * (I.root (r : 𝕜) 2)⁻¹) ^ 2)⁻¹
        (I.root (I.ext.fn "v" [y]) 2 * (I.root (r : 𝕜) 2)⁻¹) := by
    filter_upwards [hu, hv, hF0, hκ, hg] with y h1 h2 h3 h4 h5
    refine h5 _ ?_
    rw [h1.2.1, h2.2.1, mul_pow, inv_pow, hq, R.sq _ h3.2.1]
    have h6 : b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y] = 1 * (a * r) := by
      rw [← h4]; field_simp
    rw [h6]
    field_simp
    linear_combination -h6
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, hv, hF, hκ, hz] with y h1 h2 h3 h4 h5
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, h4]
    have h6 := mul_ne_zero a0 q0
    tauto
  · have h := hasDerivAt_inverse_function_of_sqrt_linear (u := fun y => I.ext.fn "u" [y]) (v := fun y => I.ext.fn "v" [y]) (ε := 1)
      (k := 1 * r) R Rt hF0.self_of_nhds.1 hv.self_of_nhds.1 hF0.self_of_nhds.2 a0 b0 (by norm_num) q0
      (by rw [hq]; ring) (by rw [← hκ.self_of_nhds]; field_simp) hz.self_of_nhds.2
    refine (h.congr_deriv (one_mul _).symm).congr_of_eventuallyEq ?_
    filter_upwards [hu, hv, hκ] with y h1 h2 h4
    rw [h1.2.1, h2.2.1, h4]
    ring

/-- RUBI 9.2 #5, over ℝ. -/
theorem rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads, Heads.derivative, Heads.piecewiseLinear, Heads.differByPositiveReal], fun E hE => ?_⟩
  intro env hcs t hF
  exact rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm_result_hasDerivAt_integrand (.realWithHeads E) (.real E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) _ rfl) (hE Heads.differByPositiveReal (by simp [rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) _ rfl)
    (fun _ h => h) InverseFunctionDerivativeLaws.real.root env t hcs hF (.of_forall fun y z _ => arctanDefined_and_hasDerivAt_real E z)

theorem rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.conditions rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.body rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) hE
  have hP := hE Heads.piecewiseLinear (by simp [rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) _ rfl
  have hA := hE Heads.differByPositiveReal (by simp [rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) _ rfl
  obtain rfl : e = rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.offCutComplex.headD (.int 0) := by simpa [rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm] using he
  simp only [rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm, List.headD_cons, ConditionHoldsWithPowers, Expr.closed, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined,
    DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, -, c3⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have hD0 : b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] + -1 * a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [t] ≠ 0 := fun h => by
    obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
    obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
    obtain ⟨r, r0, hr⟩ := c3 t (by simp only [e1]; tauto) trivial
    simp only [e1, e2] at hr
    rw [h] at hr
    refine r0.ne' ?_
    simpa using hr.symm
  refine ⟨?_, .inl ⟨fun _ => b * a * (b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] + -1 * a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [t])⁻¹, ?_⟩⟩
  · filter_upwards [hu, hv, hk] with y h1 h2 h4
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, h4]
    tauto
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hu, (hu.and (hv.and hk)).eventually_nhds] with y h1 h2
    refine ⟨((h1.1.const_mul b).mul_const _).congr_of_eventuallyEq ?_,
      mul_ne_zero (mul_ne_zero b0 a0) (inv_ne_zero hD0)⟩
    filter_upwards [h2] with w hw
    simp only [hw.1.2.1, hw.2.1.2.1, hw.2.2]

/-- RUBI 9.2 #5, over ℂ, off the cuts of the arctan in the result. -/
theorem rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm])
    (by simp [AllHeadsHaveMeaning, rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads, Heads.derivative, Heads.piecewiseLinear, Heads.differByPositiveReal])
    (fun E hE => rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm_branch_cuts_thin_complex E hE) fun E hE env hcs t hF hC => ?_
  exact rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm_result_hasDerivAt_integrand (.complexWithHeads E) (.complex E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) _ rfl) (hE Heads.differByPositiveReal (by simp [rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) _ rfl)
    (fun r h => ⟨rfl, Complex.ofReal_im r, by simpa using h⟩) InverseFunctionDerivativeLaws.complex.root env t hcs hF
    (hC.mono fun y hy z hz => arctanDefined_and_hasDerivAt_complex E (by rw [hz]; exact hy _ (by simp [rubi09_02Rule005OneOverProductOfFunctionAndSqrtFunctionClosedForm])))

theorem rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning)
    (hA : I.ext.GivesMeaning Heads.differByPositiveReal.sym Heads.differByPositiveRealMeaning)
    (hlt : ∀ r : ℝ, 0 < r → I.lt 0 (r : 𝕜))
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ y in 𝓝 t, DefinedWithPowers I P (Function.update env "x" y) rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.body)
    (hg : ∀ᶠ y in 𝓝 t, ∀ z : 𝕜, 1 + -1 * z ^ 2 =
        evalWithPowers I P (Function.update env "x" y) (rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.offCutComplex.headD (.int 0)) →
        I.fnDefined .arctanh z ∧ HasDerivAt (I.fn .arctanh) (1 + -1 * z ^ 2)⁻¹ z) :
    (∀ᶠ y in 𝓝 t, DefinedWithPowers I P (Function.update env "x" y) rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.result) ∧
      HasDerivAt (fun y => evalWithPowers I P (Function.update env "x" y) rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.body) t := by
  simp only [rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm, List.headD_cons, ConditionHoldsWithPowers, Expr.closed, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined,
    DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF hg ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, -, c3⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have hF0 : ∀ᶠ y in 𝓝 t, I.ext.fn "u" [y] ≠ 0 ∧ SquareRootDefinedAndNonzero I (I.ext.fn "v" [y]) := hF.mono fun y hy => by
    have h := K.ne_zero_of_ne_zero_or_powDefined_neg_one hy.2
    exact ⟨left_ne_zero_of_mul h, .of_root_ne_zero R hy.1.2.2 (right_ne_zero_of_mul h)⟩
  obtain ⟨r, r0, hr⟩ := c3 t trivial (by
    obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
    obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
    simp only [e1]
    tauto)
  simp only [hu.self_of_nhds.2.1, hv.self_of_nhds.2.1] at hr
  have hκ : ∀ᶠ y in 𝓝 t, -1 * (b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y]) * a⁻¹ = (r : 𝕜) :=
    hk.mono fun y hy => by rw [hy]; linear_combination hr
  obtain ⟨d1, n1⟩ := R.pos _ (hlt r r0)
  have q0 := R.root_ne_zero d1 n1
  have hq := R.sq _ d1
  have hz : ∀ᶠ y in 𝓝 t, I.fnDefined .arctanh (I.root (I.ext.fn "v" [y]) 2 * (I.root (r : 𝕜) 2)⁻¹) ∧
      HasDerivAt (I.fn .arctanh) (1 + -1 * (I.root (I.ext.fn "v" [y]) 2 * (I.root (r : 𝕜) 2)⁻¹) ^ 2)⁻¹
        (I.root (I.ext.fn "v" [y]) 2 * (I.root (r : 𝕜) 2)⁻¹) := by
    filter_upwards [hu, hv, hF0, hκ, hg] with y h1 h2 h3 h4 h5
    refine h5 _ ?_
    rw [h1.2.1, h2.2.1, mul_pow, inv_pow, hq, R.sq _ h3.2.1]
    have h6 : b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y] = -1 * (a * r) := by
      rw [← h4]; field_simp
    rw [h6]
    field_simp
    linear_combination h6
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, hv, hF, hκ, hz] with y h1 h2 h3 h4 h5
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, h4]
    have h6 := mul_ne_zero a0 q0
    tauto
  · have h := hasDerivAt_inverse_function_of_sqrt_linear (u := fun y => I.ext.fn "u" [y]) (v := fun y => I.ext.fn "v" [y]) (ε := -1)
      (k := -1 * r) R Rt hF0.self_of_nhds.1 hv.self_of_nhds.1 hF0.self_of_nhds.2 a0 b0 (by norm_num) q0
      (by rw [hq]; ring) (by rw [← hκ.self_of_nhds]; field_simp) hz.self_of_nhds.2
    refine (h.congr_deriv (one_mul _).symm).congr_of_eventuallyEq ?_
    filter_upwards [hu, hv, hκ] with y h1 h2 h4
    rw [h1.2.1, h2.2.1, h4]
    ring

theorem rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.conditions rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.body rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) hE
  have hP := hE Heads.piecewiseLinear (by simp [rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) _ rfl
  have hA := hE Heads.differByPositiveReal (by simp [rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) _ rfl
  obtain rfl : e = rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.offCutComplex.headD (.int 0) := by simpa [rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm] using he
  simp only [rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm, List.headD_cons, ConditionHoldsWithPowers, Expr.closed, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined,
    DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, -, c3⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have hD0 : b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] + -1 * a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [t] ≠ 0 := fun h => by
    obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
    obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
    obtain ⟨r, r0, hr⟩ := c3 t trivial (by simp only [e1]; tauto)
    simp only [e1, e2] at hr
    rw [h] at hr
    refine r0.ne' ?_
    simpa using hr.symm
  refine ⟨?_, .inl ⟨fun _ => b * a * (b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] + -1 * a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [t])⁻¹, ?_⟩⟩
  · filter_upwards [hu, hv, hk] with y h1 h2 h4
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, h4]
    tauto
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hu, (hu.and (hv.and hk)).eventually_nhds] with y h1 h2
    refine ⟨((h1.1.const_mul b).mul_const _).congr_of_eventuallyEq ?_,
      mul_ne_zero (mul_ne_zero b0 a0) (inv_ne_zero hD0)⟩
    filter_upwards [h2] with w hw
    simp only [hw.1.2.1, hw.2.1.2.1, hw.2.2]

/-- RUBI 9.2 #6, over ℂ, off the cuts of the arctanh in the result. -/
theorem rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm])
    (by simp [AllHeadsHaveMeaning, rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads, Heads.derivative, Heads.piecewiseLinear, Heads.differByPositiveReal])
    (fun E hE => rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm_branch_cuts_thin_complex E hE) fun E hE env hcs t hF hC => ?_
  exact rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm_result_hasDerivAt_integrand (.complexWithHeads E) (.complex E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) _ rfl) (hE Heads.differByPositiveReal (by simp [rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm.heads]) _ rfl)
    (fun r h => ⟨rfl, Complex.ofReal_im r, by simpa using h⟩) InverseFunctionDerivativeLaws.complex.root env t hcs hF
    (hC.mono fun y hy z hz => arctanh_defined_and_hasDerivAt_complex E (by rw [hz]; exact hy _ (by simp [rubi09_02Rule006OneOverProductOfFunctionAndSqrtFunctionClosedForm])))

theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning)
    (hA : I.ext.GivesMeaning Heads.differByPositiveReal.sym Heads.differByPositiveRealMeaning)
    (hlt : ∀ r : ℝ, 0 < r → I.lt 0 (r : 𝕜))
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ y in 𝓝 t, DefinedWithPowers I P (Function.update env "x" y) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.body)
    (hg : ∀ᶠ y in 𝓝 t, ∀ (z : 𝕜) (r : ℝ), 0 < r → SquareRootDefinedAndNonzero I (I.ext.fn "v" [y]) → 1 + -1 * z ^ 2 = (r : 𝕜) * (I.ext.fn "v" [y])⁻¹ →
        1 + -1 * z ^ 2 =
        evalWithPowers I P (Function.update env "x" y) (rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.offCutComplex.headD (.int 0)) →
        I.fnDefined .arctanh z ∧ HasDerivAt (I.fn .arctanh) (1 + -1 * z ^ 2)⁻¹ z) :
    (∀ᶠ y in 𝓝 t, DefinedWithPowers I P (Function.update env "x" y) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.result) ∧
      HasDerivAt (fun y => evalWithPowers I P (Function.update env "x" y) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.body) t := by
  simp only [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, List.headD_cons, ConditionHoldsWithPowers, Expr.closed, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined,
    DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF hg ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, ⟨-, c3⟩, -, c4⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have c4 := (hA _ _).1 c4
  have hF0 : ∀ᶠ y in 𝓝 t, SquareRootDefinedAndNonzero I (I.ext.fn "u" [y]) ∧ SquareRootDefinedAndNonzero I (I.ext.fn "v" [y]) := hF.mono fun y hy => by
    have h := K.ne_zero_of_ne_zero_or_powDefined_neg_one hy.2
    exact ⟨.of_root_ne_zero R hy.1.1.2 (left_ne_zero_of_mul h), .of_root_ne_zero R hy.1.2.2 (right_ne_zero_of_mul h)⟩
  obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
  obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
  obtain ⟨s, s0, hs⟩ := c3 t (by tauto) trivial
  simp only [e1, e2] at hs
  replace hs : a * b = (s : 𝕜) := by linear_combination hs
  obtain ⟨r, r0, hr⟩ := c4 t trivial (by simp only [e1]; tauto)
  simp only [e1, e2] at hr
  have hκ : ∀ᶠ y in 𝓝 t, b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y] = -(a * r) := hk.mono fun y hy => by
    rw [hy]
    field_simp at hr
    linear_combination -hr
  have hD : ∀ᶠ y in 𝓝 t, b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y] ≠ 0 := hκ.mono fun y hy => by
    rw [hy]
    exact neg_ne_zero.2 (mul_ne_zero a0 (by exact_mod_cast r0.ne'))
  obtain ⟨d1, n1⟩ := R.pos _ (hlt s s0)
  have q0 := R.root_ne_zero d1 n1
  have hq := R.sq _ d1
  have hz : ∀ᶠ y in 𝓝 t, I.fnDefined .arctanh (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
        (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ∧
      HasDerivAt (I.fn .arctanh) (1 + -1 * (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
        (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ^ 2)⁻¹ (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
          (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) := by
    filter_upwards [hu, hv, hF0, hκ, hg] with y h1 h2 h3 h4 h5
    have v0 := h3.2.2
    have h6 : 1 + -1 * (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 * (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ^ 2 =
        1 + -1 * b * I.ext.fn "u" [y] * (a * I.ext.fn "v" [y])⁻¹ := by
      rw [mul_pow, mul_pow, inv_pow, mul_pow, hq, R.sq _ h3.1.1, R.sq _ h3.2.1, ← hs]
      field_simp
    refine h5 _ r r0 h3.2 ?_ (by rw [h6, h1.2.1, h2.2.1])
    rw [h6]
    field_simp
    linear_combination -h4
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, hv, hF, hF0, hz] with y h1 h2 h3 h4 h5
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, hs]
    have h6 := mul_ne_zero a0 (h4.2.ne R)
    tauto
  · have h := linear_roots_deriv (u := fun y => I.ext.fn "u" [y]) (v := fun y => I.ext.fn "v" [y]) (ε := -1)
      R Rt hu.self_of_nhds.1 hv.self_of_nhds.1 hF0.self_of_nhds.1 hF0.self_of_nhds.2 a0 (by norm_num) q0
      (by rw [hq, ← hs]; ring) hD.self_of_nhds hz.self_of_nhds.2
    refine (h.congr_deriv (one_mul _).symm).congr_of_eventuallyEq ?_
    filter_upwards [hu, hv] with y h1 h2
    rw [h1.2.1, h2.2.1, hs]

/-- RUBI 9.2 #9, over ℝ. -/
theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads, Heads.derivative, Heads.piecewiseLinear, Heads.differByPositiveReal], fun E hE => ?_⟩
  intro env hcs t hF
  exact rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm_result_hasDerivAt_integrand (.realWithHeads E) (.real E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads]) _ rfl) (hE Heads.differByPositiveReal (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads]) _ rfl)
    (fun _ h => h) InverseFunctionDerivativeLaws.real.root env t hcs hF (.of_forall fun y z r r0 h1 h2 _ =>
      arctanh_defined_and_hasDerivAt_real E (by rw [h2]; exact mul_pos r0 (inv_pos.2 (real_pos_of_squareRootDefinedAndNonzero h1))))

theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.conditions rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.body rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads]) hE
  have hP := hE Heads.piecewiseLinear (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads]) _ rfl
  have hA := hE Heads.differByPositiveReal (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads]) _ rfl
  obtain rfl : e = rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.offCutComplex.headD (.int 0) := by simpa [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm] using he
  simp only [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, List.headD_cons, ConditionHoldsWithPowers, Expr.closed, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined,
    DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, -, -, c3⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have hD0 : b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] + -1 * a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [t] ≠ 0 := fun h => by
    obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
    obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
    obtain ⟨r, r0, hr⟩ := c3 t trivial (by simp only [e1]; tauto)
    simp only [e1, e2] at hr
    rw [h] at hr
    refine r0.ne' ?_
    simpa using hr.symm
  have hF0 : ∀ᶠ y in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [y] ≠ 0 := hF.mono fun y hy => by
    have h := K.ne_zero_of_ne_zero_or_powDefined_neg_one hy.2
    exact (SquareRootDefinedAndNonzero.of_root_ne_zero R hy.1.2.2 (right_ne_zero_of_mul h)).2
  refine ⟨?_, .inl ⟨fun y => b * (b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [y] + -1 * a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [y]) *
    (a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [y] ^ 2)⁻¹, ?_⟩⟩
  · filter_upwards [hu, hv, hF0] with y h1 h2 h4
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    have h6 := mul_ne_zero a0 h4
    rw [e1]
    tauto
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hu, hv, hk, hF0, (hu.and hv).eventually_nhds] with y h1 h2 h3 h4 h5
    refine ⟨((((h1.1.const_mul (-1 * b)).fun_mul ((h2.1.const_mul a).fun_inv (mul_ne_zero a0 h4))).const_add
      1).congr_deriv ?_).congr_of_eventuallyEq ?_, mul_ne_zero (mul_ne_zero b0 (by rw [h3]; exact hD0))
        (inv_ne_zero (mul_ne_zero a0 (pow_ne_zero 2 h4)))⟩
    · field_simp
      ring
    · filter_upwards [h5] with w hw
      simp only [hw.1.2.1, hw.2.2.1]

/-- RUBI 9.2 #9, over ℂ, off the cuts of the arctanh in the result. -/
theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm])
    (by simp [AllHeadsHaveMeaning, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads, Heads.derivative, Heads.piecewiseLinear, Heads.differByPositiveReal])
    (fun E hE => rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm_branch_cuts_thin_complex E hE) fun E hE env hcs t hF hC => ?_
  exact rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm_result_hasDerivAt_integrand (.complexWithHeads E) (.complex E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads]) _ rfl) (hE Heads.differByPositiveReal (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm.heads]) _ rfl)
    (fun r h => ⟨rfl, Complex.ofReal_im r, by simpa using h⟩) InverseFunctionDerivativeLaws.complex.root env t hcs hF
    (hC.mono fun y hy z r _ _ _ hz => arctanh_defined_and_hasDerivAt_complex E (by rw [hz]; exact hy _ (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm])))

theorem rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning)
    (hA : I.ext.GivesMeaning Heads.differByPositiveReal.sym Heads.differByPositiveRealMeaning)
    (hB : I.ext.GivesMeaning Heads.nowhereEqual.sym Heads.nowhereEqualMeaning)
    (hlt : ∀ r : ℝ, 0 < r → I.lt 0 (r : 𝕜))
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ y in 𝓝 t, DefinedWithPowers I P (Function.update env "x" y) rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.body)
    (hg : ∀ᶠ y in 𝓝 t, ∀ z : 𝕜, 1 + 1 * z ^ 2 =
        evalWithPowers I P (Function.update env "x" y) (rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.offCutComplex.headD (.int 0)) →
        I.arctanDefined z ∧ HasDerivAt I.arctan (1 + 1 * z ^ 2)⁻¹ z) :
    (∀ᶠ y in 𝓝 t, DefinedWithPowers I P (Function.update env "x" y) rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.result) ∧
      HasDerivAt (fun y => evalWithPowers I P (Function.update env "x" y) rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.body) t := by
  simp only [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm, List.headD_cons, ConditionHoldsWithPowers, Expr.closed, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined,
    DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF hg ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, ⟨-, c4⟩, -, c3⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have c4 := (hB _ _).1 c4
  have hF0 : ∀ᶠ y in 𝓝 t, SquareRootDefinedAndNonzero I (I.ext.fn "u" [y]) ∧ SquareRootDefinedAndNonzero I (I.ext.fn "v" [y]) := hF.mono fun y hy => by
    have h := K.ne_zero_of_ne_zero_or_powDefined_neg_one hy.2
    exact ⟨.of_root_ne_zero R hy.1.1.2 (left_ne_zero_of_mul h), .of_root_ne_zero R hy.1.2.2 (right_ne_zero_of_mul h)⟩
  obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
  obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
  obtain ⟨s, s0, hs⟩ := c3 t trivial (by tauto)
  simp only [e1, e2] at hs
  replace hs : -1 * a * b = (s : 𝕜) := by linear_combination hs
  have hD0 : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := fun h => c4 t (by tauto) (by tauto) (by
    simp only [e1, e2]
    linear_combination h)
  have hD : ∀ᶠ y in 𝓝 t, b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y] ≠ 0 := hk.mono fun y hy => by
    rw [hy]; exact hD0
  obtain ⟨d1, n1⟩ := R.pos _ (hlt s s0)
  have q0 := R.root_ne_zero d1 n1
  have hq := R.sq _ d1
  have hz : ∀ᶠ y in 𝓝 t, I.arctanDefined (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
        (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ∧
      HasDerivAt I.arctan (1 + 1 * (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
        (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ^ 2)⁻¹ (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
          (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) := by
    filter_upwards [hu, hv, hF0, hD, hg] with y h1 h2 h3 h4 h5
    have v0 := h3.2.2
    have h6 : 1 + 1 * (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 * (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ^ 2 =
        1 + -1 * b * I.ext.fn "u" [y] * (a * I.ext.fn "v" [y])⁻¹ := by
      rw [mul_pow, mul_pow, inv_pow, mul_pow, hq, R.sq _ h3.1.1, R.sq _ h3.2.1, ← hs]
      field_simp
    refine h5 _ (by rw [h6, h1.2.1, h2.2.1])
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, hv, hF, hF0, hz] with y h1 h2 h3 h4 h5
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, hs]
    have h6 := mul_ne_zero a0 (h4.2.ne R)
    tauto
  · have h := linear_roots_deriv (u := fun y => I.ext.fn "u" [y]) (v := fun y => I.ext.fn "v" [y]) (ε := 1)
      R Rt hu.self_of_nhds.1 hv.self_of_nhds.1 hF0.self_of_nhds.1 hF0.self_of_nhds.2 a0 (by norm_num) q0
      (by rw [hq, ← hs]; ring) hD.self_of_nhds hz.self_of_nhds.2
    refine (h.congr_deriv (one_mul _).symm).congr_of_eventuallyEq ?_
    filter_upwards [hu, hv] with y h1 h2
    rw [h1.2.1, h2.2.1, hs]

/-- RUBI 9.2 #10, over ℝ. -/
theorem rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads, Heads.derivative, Heads.piecewiseLinear, Heads.differByPositiveReal, Heads.nowhereEqual], fun E hE => ?_⟩
  intro env hcs t hF
  exact rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm_result_hasDerivAt_integrand (.realWithHeads E) (.real E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads]) _ rfl) (hE Heads.differByPositiveReal (by simp [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads]) _ rfl) (hE Heads.nowhereEqual (by simp [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads]) _ rfl)
    (fun _ h => h) InverseFunctionDerivativeLaws.real.root env t hcs hF (.of_forall fun y z _ => arctanDefined_and_hasDerivAt_real E z)

theorem rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.conditions rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.body rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads]) hE
  have hP := hE Heads.piecewiseLinear (by simp [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads]) _ rfl
  have hA := hE Heads.nowhereEqual (by simp [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads]) _ rfl
  obtain rfl : e = rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.offCutComplex.headD (.int 0) := by simpa [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm] using he
  simp only [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm, List.headD_cons, ConditionHoldsWithPowers, Expr.closed, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined,
    DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF ⊢
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, ⟨-, c3⟩, -⟩ := hcs
  obtain ⟨a, a0, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c1
  obtain ⟨b, b0, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c2
  replace hu := hu t (hF.mono fun y hy => by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hk := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun y hy => hy.1) (hv.mono fun y hy => hy.1)
  have c3 := (hA _ _).1 c3
  have hD0 : b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] + -1 * a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [t] ≠ 0 := fun h => by
    obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
    obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
    refine c3 t (by tauto) (by tauto) ?_
    simp only [e1, e2]
    linear_combination h
  have hF0 : ∀ᶠ y in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [y] ≠ 0 := hF.mono fun y hy => by
    have h := K.ne_zero_of_ne_zero_or_powDefined_neg_one hy.2
    exact (SquareRootDefinedAndNonzero.of_root_ne_zero R hy.1.2.2 (right_ne_zero_of_mul h)).2
  refine ⟨?_, .inl ⟨fun y => b * (b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [y] + -1 * a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [y]) *
    (a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [y] ^ 2)⁻¹, ?_⟩⟩
  · filter_upwards [hu, hv, hF0] with y h1 h2 h4
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    have h6 := mul_ne_zero a0 h4
    rw [e1]
    tauto
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hu, hv, hk, hF0, (hu.and hv).eventually_nhds] with y h1 h2 h3 h4 h5
    refine ⟨((((h1.1.const_mul (-1 * b)).fun_mul ((h2.1.const_mul a).fun_inv (mul_ne_zero a0 h4))).const_add
      1).congr_deriv ?_).congr_of_eventuallyEq ?_, mul_ne_zero (mul_ne_zero b0 (by rw [h3]; exact hD0))
        (inv_ne_zero (mul_ne_zero a0 (pow_ne_zero 2 h4)))⟩
    · field_simp
      ring
    · filter_upwards [h5] with w hw
      simp only [hw.1.2.1, hw.2.2.1]

/-- RUBI 9.2 #10, over ℂ, off the cuts of the arctan in the result. -/
theorem rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm])
    (by simp [AllHeadsHaveMeaning, rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads, Heads.derivative, Heads.piecewiseLinear, Heads.differByPositiveReal, Heads.nowhereEqual])
    (fun E hE => rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm_branch_cuts_thin_complex E hE) fun E hE env hcs t hF hC => ?_
  exact rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm_result_hasDerivAt_integrand (.complexWithHeads E) (.complex E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads]) _ rfl) (hE Heads.differByPositiveReal (by simp [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads]) _ rfl) (hE Heads.nowhereEqual (by simp [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm.heads]) _ rfl)
    (fun r h => ⟨rfl, Complex.ofReal_im r, by simpa using h⟩) InverseFunctionDerivativeLaws.complex.root env t hcs hF
    (hC.mono fun y hy z hz => arctanDefined_and_hasDerivAt_complex E (by rw [hz]; exact hy _ (by simp [rubi09_02Rule010OneOverTwoSqrtsOfFunctionClosedForm])))

end

end OSR.Rubi
