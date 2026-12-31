module

public import OSR.Rubi.Chapter09.Section09_02.ProofsArctanhWithNonzeroIntercept
public import OSR.Toolkit.VariantCoverage
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.ThinCuts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter09.Section09_02.ProofsRule006OneOverProductOfFunctionAndSqrtFunctionClosedForm
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LogAbs
import OSR.Toolkit.PiecewiseLinear
import OSR.Toolkit.PiecewiseLinearRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # The two-root primitive with a nonzero affine cross-difference -/

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Use the real logarithm of the absolute ratio on both nonzero-intercept charts. -/
def rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithLogAbs : CalculusRule :=
  let z : Expr := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.int 2)) (.app2 .root (.fn "u" (.args [(.var "x")])) (.int 2))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2))) (.int (-1))))
  { rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept with
    id := "integration.rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithLogAbs"
    result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .root (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.int 2)) (.int (-1)))) (.app2 .mul (.pow (.int 2) (.int (-1)))
      (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) z)
        (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) z)) (.int (-1))))))))
    offCutReal := []
    offCutComplex := [] }

noncomputable def rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithLogAbs.heads : List HeadSemantics := rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads

set_option maxHeartbeats 700000 in

theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithLogAbs_holds_real :
    rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithLogAbs.HoldsForAllExponentsWithHeads rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithLogAbs.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithLogAbs.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads,
    Heads.derivative, Heads.piecewiseLinear, Heads.differByPositiveReal, Heads.nowhereEqual], fun E hE env hcs t hF => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have K := PowerDerivativeLaws.realWithHeads E
  have R := EllipticRadicandLaws.real E
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithLogAbs.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) hE
  have hP := hE Heads.piecewiseLinear (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithLogAbs.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
  have hA := hE Heads.differByPositiveReal (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithLogAbs.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
  have hN := hE Heads.nowhereEqual (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithLogAbs.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
  have Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u := by
    intro u hu h0
    change HasDerivAt (fun w => Real.sqrt w) (2⁻¹ * (Real.sqrt u)⁻¹) u
    simpa [one_div, mul_inv_rev, mul_comm] using Real.hasDerivAt_sqrt h0
  simp only [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithLogAbs, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, ConditionHoldsWithPowers, Expr.closed, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, ne_eq,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    forall_const, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined,
    DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hF ⊢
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
  replace hs : a * b = (s : ℝ) := by linear_combination hs
  have hr := c4 t trivial (by simp only [e1]; tauto)
  simp only [e1, e2] at hr
  have hD : ∀ᶠ y in 𝓝 t, b * I.ext.fn "u" [y] + -1 * a * I.ext.fn "v" [y] ≠ 0 := hk.mono fun y hy h => by
    rw [hy] at h
    exact hr (by rw [h, zero_mul])
  obtain ⟨d1, n1⟩ := R.pos _ s0
  have q0 := R.root_ne_zero d1 n1
  have hq := R.sq _ d1
  let z : ℝ → ℝ := fun y => I.root (s : ℝ) 2 * I.root (I.ext.fn "u" [y]) 2 *
    (a * I.root (I.ext.fn "v" [y]) 2)⁻¹
  have hz : ∀ᶠ y in 𝓝 t, 1 + -1 * z y ^ 2 ≠ 0 := by
    filter_upwards [hF0, hD] with y h3 hDy
    have v0 := h3.2.2
    have h6 : 1 + -1 * z y ^ 2 = 1 + -1 * b * I.ext.fn "u" [y] * (a * I.ext.fn "v" [y])⁻¹ := by
      dsimp [z]
      rw [mul_pow, mul_pow, inv_pow, mul_pow, hq, R.sq _ h3.1.1, R.sq _ h3.2.1, ← hs]
      field_simp
    rw [h6]
    intro h
    apply hDy
    field_simp at h
    linarith
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, hv, hF, hF0, hz] with y h1 h2 h3 h4 h5
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, hs]
    have h6 := mul_ne_zero a0 (h4.2.ne R)
    obtain ⟨g1, g2, _⟩ := Section09_02.log_ratio_deriv h5
    have := (ln_defined_abs_real E _).mpr g1
    dsimp [z] at g1 g2 this
    simp only [abs_defined_real, two_ne_zero]

    tauto
  · have h := linear_roots_deriv (u := fun y => I.ext.fn "u" [y]) (v := fun y => I.ext.fn "v" [y]) (ε := -1)
      R Rt hu.self_of_nhds.1 hv.self_of_nhds.1 hF0.self_of_nhds.1 hF0.self_of_nhds.2 a0 (by norm_num) q0
      (by rw [hq, ← hs]; ring) hD.self_of_nhds (Section09_02.log_ratio_deriv hz.self_of_nhds).2.2
    refine (h.congr_deriv (one_mul _).symm).congr_of_eventuallyEq ?_
    filter_upwards [hu, hv] with y h1 h2
    rw [h1.2.1, h2.2.1, hs, ln_abs_real]


/-- The printed affine tests, without assuming the written arctanh result has a value. -/
def rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten : CalculusRule :=
  { rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept with
    id := "integration.rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten"
    offCutComplex := [] }

def rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.heads : List HeadSemantics :=
  rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads

private theorem two_roots_real_witness : ∃ E : HeadInterpretation ℝ,
    E.Admits HeadSemantics.real rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.heads ∧
    (CoverageReading.real E).SourceAt rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten (fun _ => 0) 0 ∧
    ¬ (CoverageReading.real E).defined rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten (fun _ => 0) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.result := by
  obtain ⟨D, hD⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (by simp [AllHeadsHaveMeaning, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads, Heads.derivative, Heads.piecewiseLinear,
      Heads.differByPositiveReal, Heads.nowhereEqual] : AllHeadsHaveMeaning HeadSemantics.real rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads)
  let E : HeadInterpretation ℝ := { D with
      fn := fun n args => (if n = "u" then 2 else 1) + args.headD 0
      fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads := by
    intro h hh m hm
    cases m <;> exact hD _ hh _ hm
  let I := FieldInterpretation.real.withHeadInterpretation E
  let rd := derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) hE
  have hP := hE Heads.piecewiseLinear (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
  have hA := hE Heads.differByPositiveReal (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
  have hN := hE Heads.nowhereEqual (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.piecewiseLinear, Heads.piecewiseLinearMeaning, Heads.differByPositiveReal,
    Heads.differByPositiveRealMeaning, Heads.nowhereEqual, Heads.nowhereEqualMeaning] at hP hA hN
  have d (c t : ℝ) : HasDerivAt (fun v => c + v) 1 t := (hasDerivAt_id' t).const_add c
  have bd (c t : ℝ) : E.bindDefined ⟨"calculus1", "diff"⟩ [⟨(fun v => c + v), fun _ => True⟩] [t] :=
    (rd.dom _ _).mpr ⟨.of_forall fun _ => trivial, (d c t).differentiableAt⟩
  have bv (c t : ℝ) : E.bind ⟨"calculus1", "diff"⟩ [(fun v => c + v)] [t] = 1 :=
    (rd.val _ _).trans (d c t).deriv
  have K := PowerDerivativeLaws.realWithHeads E
  dsimp [E] at bd bv hP hA hN
  have hs : (CoverageReading.real E).SourceAt rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten (fun _ => 0) 0 := by
    refine ⟨?_, ?_⟩
    · simp only [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, CoverageReading.real,
        ConditionHoldsWithPowers, DefinedSomewhereWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies,
        eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, FieldInterpretation.withHeadInterpretation, Function.update_self,
        Int.cast_neg, Int.cast_one, Int.cast_zero, K.pow_neg_one]
      norm_num [E, bd, bv, hP, hA, hN]
      exact ⟨⟨1, one_ne_zero, d 2⟩, 1, one_ne_zero, d 1⟩
    · filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
      have h1 : 0 < 1 + t := by linarith
      have h2 : 0 < 2 + t := by linarith
      norm_num [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, CoverageReading.real,
        DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, E, PowerExtension.realWithHeads,
        intValue?_eq_some_iff, h1.le, h2.le, Real.sqrt_pos.2 h1, Real.sqrt_pos.2 h2]
  refine ⟨E, hE, hs, ?_⟩
  have h : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, CoverageReading.real,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, E, bd, bv,
    K.pow_neg_one, PowerExtension.realWithHeads, intValue?_eq_some_iff, evalBodies, eval, evalArguments, Defined, DefinedSomewhere, DefinedArguments, h.not_gt]

/-- For `u(x)=2+x` and `v(x)=1+x`, the written tests hold, but at zero
both roots are positive while the displayed arctanh argument is `√2 > 1`. -/
theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten_not_holds_real : ¬ rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.HoldsForAllExponentsWithHeads rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.heads .real := by
  intro hr
  obtain ⟨E, hE, hs, hbad⟩ := two_roots_real_witness
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten) rfl (fun _ => 0) 0 hs.1 hs.2 ?_ (hr.2 E hE)
  simpa only [Function.update_eq_self] using hbad

theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten_covered_by_variants_real :
    rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.CoveredByVariants rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.heads [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithLogAbs] .real := by
  refine ⟨by simp, ?_, ?_, fun E _ env t h => ⟨rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithLogAbs, by simp, h⟩⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE, hs, -⟩ := two_roots_real_witness
    exact ⟨E, fun _ => 0, 0, hE, hs⟩

private theorem two_roots_complex_witness : ∃ E : HeadInterpretation ℂ,
    E.Admits HeadSemantics.complex rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.heads ∧
    (CoverageReading.complex E).SourceAt rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten (fun _ => 0) 0 ∧
    ¬ (CoverageReading.complex E).defined rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten (fun _ => 0) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.result := by
  obtain ⟨D, hD⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (by simp [AllHeadsHaveMeaning, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads, Heads.derivative, Heads.piecewiseLinear,
      Heads.differByPositiveReal, Heads.nowhereEqual] : AllHeadsHaveMeaning HeadSemantics.complex rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads)
  let E : HeadInterpretation ℂ := { D with
      fn := fun n args => (if n = "u" then 2 else 1) + args.headD 0
      fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads := by
    intro h hh m hm
    cases m <;> exact hD _ hh _ hm
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) hE
  have hP := hE Heads.piecewiseLinear (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
  have hA := hE Heads.differByPositiveReal (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
  have hN := hE Heads.nowhereEqual (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.piecewiseLinear, Heads.piecewiseLinearMeaning, Heads.differByPositiveReal,
    Heads.differByPositiveRealMeaning, Heads.nowhereEqual, Heads.nowhereEqualMeaning] at hP hA hN
  have d (c t : ℂ) : HasDerivAt (fun v => c + v) 1 t := (hasDerivAt_id' t).const_add c
  have bd (c t : ℂ) : E.bindDefined ⟨"calculus1", "diff"⟩ [⟨(fun v => c + v), fun _ => True⟩] [t] :=
    (rd.dom _ _).mpr ⟨.of_forall fun _ => trivial, (d c t).differentiableAt⟩
  have bv (c t : ℂ) : E.bind ⟨"calculus1", "diff"⟩ [(fun v => c + v)] [t] = 1 :=
    (rd.val _ _).trans (d c t).deriv
  have K := (InterpretationLaws.complexWithHeads E).pow
  dsimp [E] at bd bv hP hA hN
  have hs : (CoverageReading.complex E).SourceAt rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten (fun _ => 0) 0 := by
    refine ⟨?_, ?_⟩
    · simp only [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, CoverageReading.complex,
        ConditionHoldsWithPrincipalValues, HaveValuesSomewhereOffCuts, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
        evalWithPowers, evalArgumentsWithPowers, evalBodiesOffCuts, evalBodiesAsFunctions, evalBodies,
        eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, FieldInterpretation.withHeadInterpretation, Function.update_self, PrincipalDomain.complex, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
        Int.cast_neg, Int.cast_one, Int.cast_zero, K.pow_neg_one]
      norm_num [E, bd, bv, hP, hA, hN, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.mem_slitPlane_iff]
      refine ⟨⟨1, one_ne_zero, d 2⟩, ⟨1, one_ne_zero, d 1⟩, ?_⟩
      exact ⟨1, by norm_num, by norm_num⟩
    · have ha : ∀ᶠ t : ℂ in 𝓝 0, -1 < t.re := by
        exact Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < (0 : ℂ).re))
      filter_upwards [ha] with t ht
      have h1 : (1 + t : ℂ) ∈ Complex.slitPlane := by
        apply Complex.mem_slitPlane_iff.mpr; left; simp; linarith
      have h2 : (2 + t : ℂ) ∈ Complex.slitPlane := by
        apply Complex.mem_slitPlane_iff.mpr; left; simp; linarith
      have hn1 : ComplexFunctions.sqrt (1 + t) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))
      have hn2 : ComplexFunctions.sqrt (2 + t) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h2))
      norm_num [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept,
        rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, CoverageReading.complex,
        HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers, Expr.args, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        PrincipalDomain.complex, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
        CalculusRule.residualIntegralHoles, E, PowerExtension.complexWithHeads, intValue?_eq_some_iff, h1, h2, hn1, hn2]
  refine ⟨E, hE, hs, ?_⟩
  have root1 : ComplexFunctions.sqrt (1 : ℂ) = 1 := by simp [ComplexFunctions.sqrt]
  have root2 : ComplexFunctions.sqrt (2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    simpa using (show ComplexFunctions.sqrt ((2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) by
      rw [ComplexFunctions.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
      congr 1
      norm_num)
  norm_num [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept,
    rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, CoverageReading.complex,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, HaveValuesSomewhereOffCuts, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, E, bd, bv,
    PrincipalDomain.complex, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, K.pow_neg_one, PowerExtension.complexWithHeads,
    evalBodies, evalBodiesAsFunctions, eval, evalArguments, DefinedSomewhere, Defined, DefinedArguments, Expr.args, root1, root2, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

/-- With `u(z)=2+z` and `v(z)=1+z`, the uncut written statement fails at zero:
its two roots are regular, but the displayed arctanh is on its moving cut. -/
theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten_not_holds_complex :
    ¬ rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.HoldsForAllExponentsWithHeads rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.heads .complex := by
  intro h
  obtain ⟨E, hE, hs, hbad⟩ := two_roots_complex_witness
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten) rfl (fun _ => 0) 0 hs.1 hs.2 ?_ ((h.2 E hE).2.2)
  simpa only [Function.update_eq_self] using hbad


/-- Use the reciprocal arctanh argument when the first ratio is on its cut. -/
def rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh : CalculusRule := { rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept with
  id := "integration.rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh"
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .root (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.int 2)) (.int (-1)))) (.app1 .arctanh (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.int 2)) (.app2 .root (.fn "v" (.args [(.var "x")])) (.int 2))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .root (.fn "u" (.args [(.var "x")])) (.int 2))) (.int (-1))))))
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "v" (.args [(.var "x")]))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "u" (.args [(.var "x")]))) (.int (-1)))))] }

def rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.heads : List HeadSemantics := rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads

private theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh_result_hasDerivAt_integrand {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning)
    (hA : I.ext.GivesMeaning Heads.differByPositiveReal.sym Heads.differByPositiveRealMeaning)
    (hN : I.ext.GivesMeaning Heads.nowhereEqual.sym Heads.nowhereEqualMeaning)
    (hlt : ∀ r : ℝ, 0 < r → I.lt 0 (r : 𝕜))
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (env : String → 𝕜) (t : 𝕜) (hcs : ∀ c ∈ rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ᶠ y in 𝓝 t, DefinedWithPowers I P (Function.update env "x" y) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.body)
    (hg : ∀ᶠ y in 𝓝 t, ∀ (z : 𝕜),
        1 + -1 * z ^ 2 =
        evalWithPowers I P (Function.update env "x" y) (rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.offCutComplex.headD (.int 0)) →
        I.fnDefined .arctanh z ∧ HasDerivAt (I.fn .arctanh) (1 + -1 * z ^ 2)⁻¹ z) :
    (∀ᶠ y in 𝓝 t, DefinedWithPowers I P (Function.update env "x" y) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.result) ∧
      HasDerivAt (fun y => evalWithPowers I P (Function.update env "x" y) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.result)
        (evalWithPowers I P (Function.update env "x" t) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.body) t := by
  simp only [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, List.headD_cons, ConditionHoldsWithPowers, Expr.closed, evalWithPowers, DefinedWithPowers,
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
  have hD' : ∀ᶠ y in 𝓝 t, a * I.ext.fn "v" [y] + -1 * b * I.ext.fn "u" [y] ≠ 0 :=
    hD.mono fun y hy h => hy (by linear_combination -h)
  have hz : ∀ᶠ y in 𝓝 t, I.fnDefined .arctanh (I.root (s : 𝕜) 2 * I.root (I.ext.fn "v" [y]) 2 *
        (b * I.root (I.ext.fn "u" [y]) 2)⁻¹) ∧
      HasDerivAt (I.fn .arctanh) (1 + -1 * (I.root (s : 𝕜) 2 * I.root (I.ext.fn "v" [y]) 2 *
        (b * I.root (I.ext.fn "u" [y]) 2)⁻¹) ^ 2)⁻¹ (I.root (s : 𝕜) 2 * I.root (I.ext.fn "v" [y]) 2 *
          (b * I.root (I.ext.fn "u" [y]) 2)⁻¹) := by
    filter_upwards [hv, hu, hF0, hg] with y h1 h2 h3 h5
    have v0 := h3.1.2
    have h6 : 1 + -1 * (I.root (s : 𝕜) 2 * I.root (I.ext.fn "v" [y]) 2 * (b * I.root (I.ext.fn "u" [y]) 2)⁻¹) ^ 2 =
        1 + -1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [y])⁻¹ := by
      rw [mul_pow, mul_pow, inv_pow, mul_pow, hq, R.sq _ h3.1.1, R.sq _ h3.2.1, ← hs]
      field_simp
    exact h5 _ (by rw [h6, h1.2.1, h2.2.1])
  refine ⟨?_, ?_⟩
  · filter_upwards [hv, hu, hF, hF0, hz] with y h1 h2 h3 h4 h5
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    rw [e1, e2, mul_comm b a, hs]
    have h6 := mul_ne_zero b0 (h4.1.ne R)
    tauto
  · have h := linear_roots_deriv (u := fun y => I.ext.fn "v" [y]) (v := fun y => I.ext.fn "u" [y]) (ε := -1)
      R Rt hv.self_of_nhds.1 hu.self_of_nhds.1 hF0.self_of_nhds.2 hF0.self_of_nhds.1 b0 (by norm_num) q0
      (by rw [hq, ← hs]; ring) hD'.self_of_nhds hz.self_of_nhds.2
    refine (h.congr_deriv (by rw [one_mul, mul_comm])).congr_of_eventuallyEq ?_
    filter_upwards [hv, hu] with y h1 h2
    rw [h1.2.1, h2.2.1, mul_comm b a, hs]

private theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.conditions rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.body rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hcs t hF e he => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) hE
  have hP := hE Heads.piecewiseLinear (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
  have hN := hE Heads.nowhereEqual (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
  obtain rfl : e = rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.offCutComplex.headD (.int 0) := by simpa [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm] using he
  simp only [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, List.headD_cons, ConditionHoldsWithPowers, Expr.closed, evalWithPowers, DefinedWithPowers,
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
  have hF0 : ∀ᶠ y in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [y] ≠ 0 := hF.mono fun y hy => by
    have h := K.ne_zero_of_ne_zero_or_powDefined_neg_one hy.2
    exact (SquareRootDefinedAndNonzero.of_root_ne_zero R hy.1.1.2 (left_ne_zero_of_mul h)).2
  refine ⟨?_, .inl ⟨fun y => a * (a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [y] + -1 * b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [y]) *
    (b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [y] ^ 2)⁻¹, ?_⟩⟩
  · filter_upwards [hv, hu, hF0] with y h1 h2 h4
    obtain ⟨-, e1, u1⟩ := h1
    obtain ⟨-, e2, v1⟩ := h2
    have h6 := mul_ne_zero b0 h4
    rw [e1]
    tauto
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [hv, hu, hk, hF0, (hv.and hu).eventually_nhds] with y h1 h2 h3 h4 h5
    refine ⟨((((h1.1.const_mul (-1 * a)).fun_mul ((h2.1.const_mul b).fun_inv (mul_ne_zero b0 h4))).const_add
      1).congr_deriv ?_).congr_of_eventuallyEq ?_, mul_ne_zero (mul_ne_zero a0 (by
        intro h
        apply hD0
        rw [← h3]
        linear_combination -h))
        (inv_ne_zero (mul_ne_zero b0 (pow_ne_zero 2 h4)))⟩
    · field_simp
      ring
    · filter_upwards [h5] with w hw
      simp only [hw.1.2.1, hw.2.2.1]

/-- RUBI 9.2 #9, over ℂ, off the cuts of the arctanh in the result. -/
theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.heads rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm])
    (by simp [AllHeadsHaveMeaning, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads, Heads.derivative, Heads.piecewiseLinear, Heads.differByPositiveReal, Heads.nowhereEqual])
    (fun E hE => rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh_branch_cuts_thin_complex E hE) fun E hE env hcs t hF hC => ?_
  exact rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh_result_hasDerivAt_integrand (.complexWithHeads E) (.complex E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) hE)
    (hE Heads.piecewiseLinear (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl) (hE Heads.differByPositiveReal (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl)
    (hE Heads.nowhereEqual (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl)
    (fun r h => ⟨rfl, Complex.ofReal_im r, by simpa using h⟩) InverseFunctionDerivativeLaws.complex.root env t hcs hF
    (hC.mono fun y hy z hz => arctanh_defined_and_hasDerivAt_complex E (by rw [hz]; exact hy _ (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm])))


/-- At zero, `u(z) = 2 + z` and `v(z) = 1 + z` need the reciprocal chart. -/
theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh_instance :
    (2 : ℂ) ∈ Complex.slitPlane ∧ (1 : ℂ) ∈ Complex.slitPlane ∧
      1 - (1 : ℂ) / 2 ∈ Complex.slitPlane ∧ 1 - (2 : ℂ) / 1 ∉ Complex.slitPlane := by
  norm_num [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]

private theorem reciprocal_ratio_off_cut {w : ℂ} (hn : 1 + -w ≠ 0)
    (h : 1 + -w ∉ Complex.slitPlane) : 1 + -w⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, not_or] at h
  have hi : w.im = 0 := by simpa using not_ne_iff.mp h.2
  have hr : 1 ≤ w.re := by
    have hp : 1 - w.re ≤ 0 := by simpa [sub_eq_add_neg] using not_lt.mp h.1
    linarith
  have hne : 1 ≠ w.re := fun e => hn (Complex.ext (by simp [← e]) (by simp [hi]))
  have hw : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hi])
  have hlt : w.re⁻¹ < 1 := inv_lt_one_of_one_lt₀ (lt_of_le_of_ne hr hne)
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [hw, ← Complex.ofReal_inv, Complex.add_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re]
  linarith

/-- The nonzero affine cross-difference prevents the two arctanh charts from
failing at the same point. -/
theorem rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten_covered_by_variants_complex :
    rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.CoveredByVariants rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.heads [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE, hs, _⟩ := two_roots_complex_witness
    exact ⟨E, fun _ => 0, 0, hE, hs⟩
  · intro E hE env t ht
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    have L := PrincipalValueLaws.complexWithHeads E
    have K := PowerDerivativeLaws.complexWithHeads E
    have R := EllipticRadicandLaws.complex E
    have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) hE
    have hP := hE Heads.piecewiseLinear (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
    have hN := hE Heads.nowhereEqual (by simp [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.heads, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.heads]) _ rfl
    have hcs : ∀ c ∈ rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.conditions, ConditionHoldsWithPowers I P env c := by
      intro c hc
      exact conditionHoldsWithPowers_of_conditionHoldsWithPrincipalValues L
        (List.all_eq_true.mp (by decide : rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.conditions.all Condition.hasNoConstantBases = true) _ hc)
        (ht.1 c hc)
    have hb : ∀ᶠ y in 𝓝 t, DefinedWithPowers I P (Function.update env "x" y) rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.body :=
      ht.2.mono fun y hy => definedWithPowers_of_hasValueOffCuts L (by decide) hy
    dsimp only [I, P] at hcs hb
    simp only [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, ConditionHoldsWithPowers, Expr.closed, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers, DefinedArgumentsWithPowers, ne_eq,
      Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, toInt?_neg_one, Option.some.injEq, exists_eq_left',
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined,
      DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, K.pow_neg_one] at hcs hb
    obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, -, -, c3⟩ := hcs
    obtain ⟨a, a0, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c1
    obtain ⟨b, b0, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq hP rd c2
    replace hu := hu t (hb.mono fun y hy => by tauto)
    replace hv := hv t (hb.mono fun y hy => by tauto)
    have c3 := (hN _ _).1 c3
    have hD0 : b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] + -1 * a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [t] ≠ 0 := fun h => by
      obtain ⟨-, e1, u1⟩ := hu.self_of_nhds
      obtain ⟨-, e2, v1⟩ := hv.self_of_nhds
      have hr := c3 t trivial (by simp only [e1]; tauto)
      simp only [e1, e2, h, zero_mul] at hr
      exact hr rfl
    have huv : ∀ᶠ y in 𝓝 t, I.ext.fn "u" [y] ≠ 0 ∧ I.ext.fn "v" [y] ≠ 0 := hb.mono fun y hy => by
      have h := K.ne_zero_of_ne_zero_or_powDefined_neg_one hy.2
      exact ⟨(SquareRootDefinedAndNonzero.of_root_ne_zero R hy.1.1.2 (left_ne_zero_of_mul h)).2,
        (SquareRootDefinedAndNonzero.of_root_ne_zero R hy.1.2.2 (right_ne_zero_of_mul h)).2⟩
    let U (y : ℂ) := b * I.ext.fn "u" [y]
    let V (y : ℂ) := a * I.ext.fn "v" [y]
    have hU := (hu.self_of_nhds.1.const_mul b).continuousAt
    have hV := (hv.self_of_nhds.1.const_mul a).continuousAt
    have hu0 : U t ≠ 0 := mul_ne_zero b0 huv.self_of_nhds.1
    have hv0 : V t ≠ 0 := mul_ne_zero a0 huv.self_of_nhds.2
    have hne : 1 + -(U t / V t) ≠ 0 := by
      intro he
      apply hD0
      have heq : U t / V t = 1 := by linear_combination -he
      have := (div_eq_iff hv0).mp heq
      dsimp only [U, V, I] at this
      linear_combination this
    have charts : (∀ᶠ y in 𝓝 t, 1 + -(U y / V y) ∈ Complex.slitPlane) ∨
        (∀ᶠ y in 𝓝 t, 1 + -(V y / U y) ∈ Complex.slitPlane) := by
      by_cases h : 1 + -(U t / V t) ∈ Complex.slitPlane
      · exact .inl (((hU.div hV hv0).neg.const_add 1).eventually (Complex.isOpen_slitPlane.mem_nhds h))
      · have hs : 1 + -(V t / U t) ∈ Complex.slitPlane := by
          rw [show V t / U t = (U t / V t)⁻¹ by simp]
          exact reciprocal_ratio_off_cut hne h
        exact .inr (((hV.div hU hu0).neg.const_add 1).eventually (Complex.isOpen_slitPlane.mem_nhds hs))
    rcases charts with h | h
    · refine ⟨rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, by simp, ht.1, ?_⟩
      filter_upwards [ht.2, hu, hv, huv, h] with y hy h1 h2 hn hsl
      apply hasValueOffCuts_undefinedOnBranchCutsOf hy
      intro e he
      obtain rfl : e = rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept.offCutComplex.headD (.int 0) := by
        simpa [CoverageReading.complex, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm] using he
      constructor
      · apply hasValueOffCuts_of_definedWithPowers L _
        simp only [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten, List.headD_cons, DefinedWithPowers, DefinedArgumentsWithPowers,
          evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions,
          evalBodies, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
          Expr.closed, Function.update_self, true_and, and_true, Int.cast_one, Int.cast_neg, Int.reduceNeg, toInt?_neg_one, Option.some.injEq, exists_eq_left', Int.reduceLT, K.pow_neg_one]
        simp only [h1.2.1, h2.2.1]
        have hh := mul_ne_zero a0 hn.2
        tauto
      · simpa only [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten, List.headD_cons, evalWithPowers,
          evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies,
          eval, evalArguments, Function.update_self, Int.cast_one, Int.cast_neg, K.pow_neg_one, h1.2.1,
          h2.2.1, U, V, div_eq_mul_inv, neg_one_mul, neg_mul, one_mul] using hsl
    · refine ⟨rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh, by simp, ht.1, ?_⟩
      filter_upwards [ht.2, hu, hv, huv, h] with y hy h1 h2 hn hsl
      apply hasValueOffCuts_undefinedOnBranchCutsOf hy
      intro e he
      obtain rfl : e = rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh.offCutComplex.headD (.int 0) := by
        simpa [CoverageReading.complex, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh] using he
      constructor
      · apply hasValueOffCuts_of_definedWithPowers L _
        simp only [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten, List.headD_cons, DefinedWithPowers, DefinedArgumentsWithPowers,
          evalWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions,
          evalBodies, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
          Expr.closed, Function.update_self, true_and, and_true, Int.cast_one, Int.cast_neg, Int.reduceNeg, toInt?_neg_one, Option.some.injEq, exists_eq_left', Int.reduceLT, K.pow_neg_one]
        simp only [h1.2.1, h2.2.1]
        have hh := mul_ne_zero b0 hn.1
        tauto
      · simpa only [rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithReciprocalArctanh, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormWithNonzeroIntercept, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedForm, rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten, List.headD_cons, evalWithPowers,
          evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies,
          eval, evalArguments, Function.update_self, Int.cast_one, Int.cast_neg, K.pow_neg_one, h1.2.1,
          h2.2.1, U, V, div_eq_mul_inv, neg_one_mul, neg_mul, one_mul] using hsl

end
end OSR.Rubi
