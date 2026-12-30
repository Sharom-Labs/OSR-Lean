module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules044To076WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.AffineQuadraticOrderLowering
public import OSR.Toolkit.RaisingAtSharedQuadraticRoot
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Affine raising instead of division by a zero resultant -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.RaisingAtSharedQuadraticRoot

/-- At a shared root keep the original power bases and raise the first affine order. -/
def rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtSharedRootByRaising : CalculusRule :=
  { rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction.id ++ "AtSharedRootByRaising"
    result := result (z 1)
    integrals := [("I1", residual (z 1) (z 0))]
    conditions := conditions }

theorem rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtSharedRootByRaising_holds_real :
    rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtSharedRootByRaising.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (unweighted_reduction InterpretationLaws.real)

theorem rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtSharedRootByRaising_holds_complex :
    rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtSharedRootByRaising.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (unweighted_reduction InterpretationLaws.complex)

private theorem sample_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 3 * v + 2 * v ^ 2 := by
  have h : ContinuousAt (fun v : ℝ => 1 + 3 * v + 2 * v ^ 2) 0 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

private theorem sample_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + 3 * v + 2 * v ^ 2 ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun v : ℂ => 1 + 3 * v + 2 * v ^ 2) 0 := by fun_prop
  exact h.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

private theorem affine_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
  (continuousAt_const.add continuousAt_id).eventually (lt_mem_nhds (by norm_num))

private theorem affine_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
  (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, v, z, add, mul, m, p, e, a, b, c, d, x, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update] $loc)

/-- At zero first-affine slope, extract its stationary power. -/
def rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtStationaryAffine : CalculusRule :=
  AffineQuadraticOrderLowering.stationaryRule rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction false

theorem rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtStationaryAffine_holds_real :
    rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtStationaryAffine.HoldsForAllExponents .real :=
  AffineQuadraticOrderLowering.stationary_sound InterpretationLaws.real false

theorem rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtStationaryAffine_holds_complex :
    rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtStationaryAffine.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| AffineQuadraticOrderLowering.stationary_sound InterpretationLaws.complex false

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, complex_sqrt_one,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, assignmentWithIntegralValues, substitutedValueAtWithPowers,
    List.lookup, List.head!])

/-- Restore the release selectors without changing the result. -/
def rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  {rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction.id ++ "AsWritten"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:60"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
      .gt (.var "p") (.int 0)] }

/-- At the regular source point, a shared root makes the resultant in the written result vanish. -/
theorem rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℝ := fun s => if s = "m" then -4 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · real_defined [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample_real, affine_real] with v hv hl
    real_defined [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, env, Function.update, hv, hl, hv.ne', hl.ne', Real.sqrt_pos.2 hv, Real.sqrt_pos.2 hl]
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.real, PowerExtension.real]

/-- At the regular source point, a shared root makes the resultant in the written result vanish. -/
theorem rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten
  let env : String → ℂ := fun s => if s = "m" then -4 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, env]
  · filter_upwards [sample_complex, affine_complex] with v hv hl
    complex_defined [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, env, hv, hl, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero hl]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, env]

/-- Split the resultant into its ordinary and shared-root cases; the written
    order tests exclude the additional rate zero. -/
theorem rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten []
      [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtStationaryAffine, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtSharedRootByRaising] .real := by
  let env : String → ℝ := fun s => if s = "m" then -4 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten, env] at ⊢
  · filter_upwards [sample_real, affine_real] with u hv ha
    read_chart [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, env, hv, ha, hv.ne', ha.ne'] at ⊢
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtStationaryAffine, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtStationaryAffine, AffineQuadraticOrderLowering.stationaryRule,
        AffineQuadraticOrderLowering.stationaryTest, AffineQuadraticReciprocals.v, AffineQuadraticReciprocals.i, v, z, e, he] at ⊢
    · have horder := ht.1 (.eq (add (add m (mul (z 2) p)) (z 2)) (z 0)) (by simp [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten])
      have halt := ht.1 (.gt p (z 0)) (by simp [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten])
      read_chart [v, z, add, mul, m, p, e] at horder halt
      change env "m" + 2 * env "p" + 2 = 0 at horder
      change 0 < env "p" at halt
      have hrate : env "m" + env "p" + 1 ≠ 0 := by
        intro hz; linarith
      have h2p : 2 * env "p" + 1 ≠ 0 := by
        intro hz; linarith
      let R := env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") + env "a" * env "e" ^ 2
      by_cases hr : R = 0
      · dsimp only [R] at hr
        refine ⟨rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtSharedRootByRaising, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtSharedRootByRaising, conditions, rate, rootTest, hr, he, hrate] at ⊢
      · have hR : env "a" * env "e" ^ 2 + env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") ≠ 0 := by
          intro hz
          apply hr
          dsimp [R]
          linear_combination hz
        refine ⟨rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, hR, horder, h2p] at ⊢

/-- Split the resultant into its ordinary and shared-root cases; the written
    order tests exclude the additional rate zero. -/
theorem rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten []
      [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtStationaryAffine, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtSharedRootByRaising] .complex := by
  let env : String → ℂ := fun s => if s = "m" then -4 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten, env] at ⊢
  · filter_upwards [sample_complex, affine_complex] with u hv ha
    read_chart [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, env, hv, ha, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero ha] at ⊢
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtStationaryAffine, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtStationaryAffine, AffineQuadraticOrderLowering.stationaryRule,
        AffineQuadraticOrderLowering.stationaryTest, AffineQuadraticReciprocals.v, AffineQuadraticReciprocals.i, v, z, e, he] at ⊢
    · have horder := ht.1 (.eq (add (add m (mul (z 2) p)) (z 2)) (z 0)) (by simp [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten])
      have halt := ht.1 (.gt p (z 0)) (by simp [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAsWritten])
      read_chart [v, z, add, mul, m, p, e] at horder halt
      have hre := congrArg Complex.re horder
      replace halt := halt.2
      norm_num [Complex.mul_re] at hre halt
      have hrate : env "m" + env "p" + 1 ≠ 0 := by
        intro hz
        have hRe := congrArg Complex.re hz
        norm_num at hRe
        linarith
      have h2p : 2 * env "p" + 1 ≠ 0 := by
        intro hz
        have hRe := congrArg Complex.re hz
        norm_num [Complex.mul_re] at hRe
        linarith
      let R := env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") + env "a" * env "e" ^ 2
      by_cases hr : R = 0
      · dsimp only [R] at hr
        refine ⟨rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtSharedRootByRaising, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReductionAtSharedRootByRaising, conditions, rate, rootTest, hr, he, hrate] at ⊢
      · have hR : env "a" * env "e" ^ 2 + env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") ≠ 0 := by
          intro hz
          apply hr
          dsimp [R]
          linear_combination hz
        refine ⟨rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_02Rule060LinearPowerTimesQuadraticPowerReduction, hR, horder, h2p] at ⊢

end OSR.Rubi
