module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_02.StatedRules005To013
public import OSR.Toolkit.EllipticRoot
public import OSR.Toolkit.ReadsDerivative
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.PiecewiseLinear
import OSR.Toolkit.PiecewiseLinearRoots

@[expose] public section
noncomputable section

/-! # The two-root primitive with a nonzero affine cross-difference -/

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Over ℂ only the nonzero difference of affine intercepts is needed. -/
def rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept : CalculusRule := { rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm with
  id := "integration.rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept"
  legacyId := some "rubi:9 Miscellaneous/9.2 Piecewise linear functions:9"
  conditions := [.pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "piecewiseLinear"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))), (.int 0)]) (.args []),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.int 0), (.app2 .mul (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")])))) (.pow (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.int (-1))))]) (.args [])] }

def rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads : List HeadSemantics :=
  [Heads.derivative, Heads.piecewiseLinear, Heads.differByPositiveReal, Heads.nowhereEqual]

theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept_result_hasDerivAt_integrand (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning)
    (hA : I.ext.GivesMeaning Heads.differByPositiveReal.sym Heads.differByPositiveRealMeaning)
    (hN : I.ext.GivesMeaning Heads.nowhereEqual.sym Heads.nowhereEqualMeaning)
    (hlt : ∀ r : ℝ, 0 < r → I.lt 0 (r : 𝕜))
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ y in 𝓝 t, DefinedWithPowers I P (Function.update env "x" y) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.body)
    (hg : ∀ᶠ y in 𝓝 t, ∀ (z : 𝕜),
        1 + -1 * z ^ 2 =
        evalWithPowers I P (Function.update env "x" y) (rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.offCutComplex.headD (.int 0)) →
        I.fnDefined .arctanh z ∧ HasDerivAt (I.fn .arctanh) (1 + -1 * z ^ 2)⁻¹ z) :
    (∀ᶠ y in 𝓝 t, DefinedWithPowers I P (Function.update env "x" y) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.result) ∧
      HasDerivAt (fun y => evalWithPowers I P (Function.update env "x" y) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.result)
        (evalWithPowers I P (Function.update env "x" t) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.body) t := by
  simp only [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, List.headD_cons, ConditionHoldsWithPowers, Expr.closed, evalWithPowers, DefinedWithPowers,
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
  have c4 := (hN _ _).1 c4
  have hF0 : ∀ᶠ y in 𝓝 t, SquareRootDefinedAndNonzero I (I.ext.fn "u" [y]) ∧ SquareRootDefinedAndNonzero I (I.ext.fn "v" [y]) := hF.mono fun y hy => by
    have h := K.ne_zero_of_ne_zero_or_powDefined_neg_one hy.2
    exact ⟨.of_root_ne_zero R hy.1.1.2 (left_ne_zero_of_mul h), .of_root_ne_zero R hy.1.2.2 (right_ne_zero_of_mul h)⟩
  obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
  obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
  obtain ⟨s, s0, hs⟩ := c3 t (by tauto) trivial
  simp only [e1, e2] at hs
  replace hs : a * b = (s : 𝕜) := by linear_combination hs
  have hr := c4 t trivial (by simp only [e1]; tauto)
  simp only [e1, e2] at hr
  have hD : ∀ᶠ y in 𝓝 t, b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y] ≠ 0 := hk.mono fun y hy h => by
    rw [hy] at h
    exact hr (by rw [h, zero_mul])
  obtain ⟨d1, n1⟩ := R.pos _ (hlt s s0)
  have q0 := R.root_ne_zero d1 n1
  have hq := R.sq _ d1
  have hz : ∀ᶠ y in 𝓝 t, I.fnDefined .arctanh (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
        (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ∧
      HasDerivAt (I.fn .arctanh) (1 + -1 * (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
        (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ^ 2)⁻¹ (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 *
          (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) := by
    filter_upwards [hu, hv, hF0, hg] with y h1 h2 h3 h5
    have v0 := h3.2.2
    have h6 : 1 + -1 * (I.root (s : 𝕜) 2 * I.root (I.ext.fn "u" [y]) 2 * (a * I.root (I.ext.fn "v" [y]) 2)⁻¹) ^ 2 =
        1 + -1 * b * I.ext.fn "u" [y] * (a * I.ext.fn "v" [y])⁻¹ := by
      rw [mul_pow, mul_pow, inv_pow, mul_pow, hq, R.sq _ h3.1.1, R.sq _ h3.2.1, ← hs]
      field_simp
    exact h5 _ (by rw [h6, h1.2.1, h2.2.1])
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

theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.conditions rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.body rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) hE
  have hP := hE Heads.piecewiseLinear (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
  have hN := hE Heads.nowhereEqual (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
  obtain rfl : e = rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.offCutComplex.headD (.int 0) := by simpa [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm] using he
  simp only [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, List.headD_cons, ConditionHoldsWithPowers, Expr.closed, evalWithPowers, DefinedWithPowers,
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
  have c3 := (hN _ _).1 c3
  have hD0 : b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] + -1 * a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [t] ≠ 0 := fun h => by
    obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
    obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
    have hr := c3 t trivial (by simp only [e1]; tauto)
    simp only [e1, e2, h, zero_mul] at hr
    exact hr rfl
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
theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm])
    (by simp [AllHeadsHaveMeaning, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads, Heads.derivative, Heads.piecewiseLinear, Heads.differByPositiveReal, Heads.nowhereEqual])
    (fun E hE => rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept_branch_cuts_thin_complex E hE) fun E hE env hcs t hF hC => ?_
  exact rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept_result_hasDerivAt_integrand (.complexWithHeads E) (.complex E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl) (hE Heads.differByPositiveReal (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl)
    (hE Heads.nowhereEqual (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl)
    (fun r h => ⟨rfl, Complex.ofReal_im r, by simpa using h⟩) InverseFunctionDerivativeLaws.complex.root env t hcs hF
    (hC.mono fun y hy z hz => arctanh_defined_and_hasDerivAt_complex E (by rw [hz]; exact hy _ (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm])))

/-- At `x = 1` the affine inputs `x + 1 + i` and `x + 2` meet the written chart. -/
theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept_instance :
    let u : ℂ := 2 + Complex.I
    let v : ℂ := 3
    u ∈ Complex.slitPlane ∧ v ∈ Complex.slitPlane ∧
      u - v ≠ 0 ∧ (u - v).im ≠ 0 ∧ 1 - u / v ∈ Complex.slitPlane := by
  have him : (1 - (2 + Complex.I) / (3 : ℂ)).im = -(1 / 3 : ℝ) := by
    norm_num [Complex.div_im]
  have hab : ((2 + Complex.I : ℂ) - 3).im = 1 := by norm_num
  refine ⟨Complex.mem_slitPlane_iff.mpr (.inr (by norm_num)),
    Complex.mem_slitPlane_iff.mpr (.inl (by norm_num)),
    fun h => by rw [h] at hab; norm_num at hab,
    by rw [hab]; norm_num, Complex.mem_slitPlane_iff.mpr (.inr (by rw [him]; norm_num))⟩

/-- If the cross-difference vanishes, the arctanh argument has square one. -/
theorem piecewise_linear_root_arctanh_cut_of_zero_cross_difference {a b u v : ℂ}
    (ha : a ≠ 0) (hv : v ≠ 0) (h : b * u = a * v) :
    1 - b * u / (a * v) ∉ Complex.slitPlane := by
  rw [h, div_self (mul_ne_zero ha hv), sub_self]
  exact fun h => Complex.slitPlane_ne_zero h rfl

end
end OSR.Rubi
