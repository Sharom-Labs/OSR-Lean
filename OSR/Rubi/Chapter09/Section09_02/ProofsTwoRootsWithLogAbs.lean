module

public import OSR.Rubi.Chapter09.Section09_02.ProofsArctanhWithNonzeroIntercept
public import OSR.Toolkit.VariantCoverage
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter09.Section09_02.ProofsRule006OneOverProductOfFunctionAndSqrtFunctionClosedForm
import OSR.Toolkit.LinearCombination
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
    id := "integration.rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten" }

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
    ¬ (∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.heads →
      let S := CoverageReading.complex E
      rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.HoldsOnDomain
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (S.defined rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten) S.condition rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten.body) := by
  intro h
  obtain ⟨E, hE, hs, hbad⟩ := two_roots_complex_witness
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi09_02Rule009OneOverTwoSqrtsOfFunctionClosedFormAsWritten) rfl (fun _ => 0) 0 hs.1 hs.2 ?_ (h E hE)
  simpa only [Function.update_eq_self] using hbad

end
end OSR.Rubi
