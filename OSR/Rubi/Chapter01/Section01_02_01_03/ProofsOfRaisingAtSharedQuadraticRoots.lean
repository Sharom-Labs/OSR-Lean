module

public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsOfWrittenSharedQuadraticResultants
public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsReductionsWeakestRules024To052WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.AffineQuadraticOrderLowering
public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsReductionsWeakestRules110To112WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.RaisingAtSharedQuadraticRoot
public import OSR.Toolkit.CenteredAffineQuadraticWithResultant
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.LogarithmicDerivative

@[expose] public section

/-! # Affine raising instead of division by a zero resultant -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.RaisingAtSharedQuadraticRoot
private theorem odd_half_ne_int {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {v : 𝕜} (a : ℤ)
    (ha : ¬ (2 : ℤ) ∣ a) (hv : v * ((2 : ℤ) : 𝕜) = (a : 𝕜)) (k : ℤ) : v ≠ k :=
  fun h => InterpretationLaws.not_exists_int_and_of_not_dvd (𝕜 := 𝕜) (Q := fun _ => True)
    a 2 ha hv ⟨k, h, trivial⟩

/-- At a shared root keep the original power bases and raise the first affine order. -/
def rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtSharedRootByRaising : CalculusRule :=
  { rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction.id ++ "AtSharedRootByRaising"
    result := result numerator
    integrals := [("I1", residual numerator (v "g"))]
    conditions := conditions }

theorem rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtSharedRootByRaising_holds_real :
    rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtSharedRootByRaising.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (affine_weighted_reduction InterpretationLaws.real)

theorem rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtSharedRootByRaising_holds_complex :
    rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtSharedRootByRaising.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (affine_weighted_reduction InterpretationLaws.complex)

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
def rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine : CalculusRule :=
  AffineQuadraticOrderLowering.stationaryRule rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction true

theorem rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine_holds_real :
    rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine.HoldsForAllExponents .real :=
  AffineQuadraticOrderLowering.stationary_sound InterpretationLaws.real true

theorem rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine_holds_complex :
    rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| AffineQuadraticOrderLowering.stationary_sound InterpretationLaws.complex true

/-- Split the resultant into its ordinary and shared-root cases; the written
    order tests exclude the additional rate zero. -/
theorem rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten []
      [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtSharedRootByRaising] .real := by
  let env : String → ℝ := fun s => if s = "m" then -5 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, env] at ⊢
  · filter_upwards [sample_real, affine_real] with u hv ha
    read_chart [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hv, ha, hv.ne', ha.ne'] at ⊢
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, AffineQuadraticOrderLowering.stationaryRule,
        AffineQuadraticOrderLowering.stationaryTest, AffineQuadraticReciprocals.v, AffineQuadraticReciprocals.i, v, z, e, he] at ⊢
    · have horder := ht.1 (.gt (z 0) (add m (mul (z 2) p))) (by simp [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten])
      have halt := ht.1 (.gt (z (-2)) m) (by simp [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten])
      read_chart [v, z, add, mul, m, p, e] at horder halt
      change env "m" + 2 * env "p" < 0 at horder
      change env "m" < -2 at halt
      have hrate : env "m" + env "p" + 1 ≠ 0 := by
        intro hz; linarith
      have hm1 : env "m" + 1 ≠ 0 := by
        intro hz; linarith
      have hm2 : env "m" + 2 ≠ 0 := by
        intro hz; linarith
      let R := env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") + env "a" * env "e" ^ 2
      by_cases hr : R = 0
      · dsimp only [R] at hr
        refine ⟨rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtSharedRootByRaising, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtSharedRootByRaising, conditions, rate, rootTest, hr, he, hrate] at ⊢
      · have hR : env "a" * env "e" ^ 2 + env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") ≠ 0 := by
          intro hz
          apply hr
          dsimp [R]
          linear_combination hz
        refine ⟨rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, hR, he, hm1, hm2] at ⊢

/-- Split the resultant into its ordinary and shared-root cases; the written
    order tests exclude the additional rate zero. -/
theorem rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten []
      [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtSharedRootByRaising] .complex := by
  let env : String → ℂ := fun s => if s = "m" then -5 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, env] at ⊢
  · filter_upwards [sample_complex, affine_complex] with u hv ha
    read_chart [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hv, ha, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero ha] at ⊢
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, AffineQuadraticOrderLowering.stationaryRule,
        AffineQuadraticOrderLowering.stationaryTest, AffineQuadraticReciprocals.v, AffineQuadraticReciprocals.i, v, z, e, he] at ⊢
    · have horder := ht.1 (.gt (z 0) (add m (mul (z 2) p))) (by simp [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten])
      have halt := ht.1 (.gt (z (-2)) m) (by simp [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten])
      read_chart [v, z, add, mul, m, p, e] at horder halt
      replace horder := horder.2
      replace halt := halt.2
      have hrate : env "m" + env "p" + 1 ≠ 0 := by
        intro hz
        have hRe := congrArg Complex.re hz
        norm_num at hRe
        linarith
      have hm1 : env "m" + 1 ≠ 0 := by
        intro hz
        have hRe := congrArg Complex.re hz
        norm_num at hRe
        linarith
      have hm2 : env "m" + 2 ≠ 0 := by
        intro hz
        have hRe := congrArg Complex.re hz
        norm_num at hRe
        linarith
      let R := env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") + env "a" * env "e" ^ 2
      by_cases hr : R = 0
      · dsimp only [R] at hr
        refine ⟨rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtSharedRootByRaising, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReductionAtSharedRootByRaising, conditions, rate, rootTest, hr, he, hrate] at ⊢
      · have hR : env "a" * env "e" ^ 2 + env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") ≠ 0 := by
          intro hz
          apply hr
          dsimp [R]
          linear_combination hz
        refine ⟨rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, hR, he, hm1, hm2] at ⊢

abbrev weight111 := Expr.pow numerator (v "n")
abbrev loweredQuad := Expr.pow quad (add p (z (-1)))
abbrev squaredSlope := Expr.pow e (z 2)
abbrev inverseSlopeSquare := Expr.pow squaredSlope (z (-1))
abbrev tests111 : List Condition := [rootTest, .ne e (z 0)]

/-- At a shared root, lower the quadratic order and cancel the affine denominator
    without merging or rebranching either original power. -/
def rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation : CalculusRule :=
  { rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion with
    id := rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion.id ++ "AtSharedRootByCancellation"
    result := mul inverseSlopeSquare (v "I1")
    integrals := [("I1", mul (mul secondFactor weight111) loweredQuad)]
    conditions := tests111 }

private theorem cancellation111 {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation.conditions
      rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation.body rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation.result rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation.integrals := by
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t ht => ?_
  simp [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation, tests111, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] at hc
  have he : env "e" ≠ 0 := hc.2
  have hr : env "c" * env "d"^2 - env "b" * env "d" * env "e" + env "a" * env "e"^2 = 0 := by
    linear_combination hc.1
  let Q := quadraticValue (env "a") (env "b") (env "c") t
  let A := affineValue (env "d") (env "e") t
  let B := secondFactorValue (env "b") (env "c") (env "d") (env "e") t
  let N := P.pow (env "f" + env "g" * t) (env "n")
  have hQ : P.powDefined Q (env "p") := by
    simpa [Q, quadraticValue, exprValue, Function.update] using ht.self_of_nhds.1.2.2.2
  have hA : A ≠ 0 := by
    simpa [A, affineValue, TermIsDefined, Expr.closed, exprValue, Function.update] using ht.self_of_nhds.2
  have hQ' := L.pow.defined_add_neg_one hQ
  have he2 : env "e" ^ 2 ≠ 0 := pow_ne_zero _ he
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hn : TermIsDefined I P (Function.update env "x" t) weight111 := ht.self_of_nhds.1.1
    have hp : TermIsDefined I P (Function.update env "x" t) loweredQuad := by
      simpa [loweredQuad, Q, quadraticValue, TermIsDefined, Expr.closed, exprValue, Function.update] using hQ'
    exact ⟨⟨⟨by simp [secondFactor, TermIsDefined, Expr.closed], hn⟩, hp⟩, trivial⟩
  · simpa [inverseSlopeSquare, squaredSlope, TermIsDefined, Expr.closed, exprValue, Function.update] using he2
  · simpa [inverseSlopeSquare, squaredSlope, exprValue, Function.update] using hasDerivAt_const t ((env "e" ^ 2)⁻¹)
  · have h := congrArg (fun q => N * q) (cancel_affine_denominator L.pow he hr hQ hA)
    change N * (P.pow Q (env "p") / A) = N * ((env "e"^2)⁻¹ * (B * P.pow Q (env "p" - 1))) at h
    simpa [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation,
      rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, inverseSlopeSquare, squaredSlope, weight111, loweredQuad, secondFactor, exprValue, Function.update,
      A, B, Q, N, affineValue, quadraticValue, secondFactorValue, div_eq_mul_inv, sub_eq_add_neg,
      mul_assoc, mul_left_comm, mul_comm] using h.symm

theorem rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation_holds_real :
    rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation.HoldsForAllExponents .real := .of_off_all_cuts_real (cancellation111 InterpretationLaws.real)

theorem rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation_holds_complex :
    rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) (cancellation111 InterpretationLaws.complex)

/-- At zero denominator slope, pull out its constant inverse. -/
def rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtStationaryAffine : CalculusRule :=
  { rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion with
    id := rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion.id ++ "AtStationaryAffine"
    result := mul (.pow d (z (-1))) (v "I1")
    integrals := [("I1", mul weight111 (.pow quad p))]
    conditions := [.eq e (z 0)] }

theorem rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtStationaryAffine_holds_real :
    rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtStationaryAffine.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| StationaryDenominator.pull_inverse InterpretationLaws.real StationaryDenominator.first_affine (by decide)

theorem rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtStationaryAffine_holds_complex :
    rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtStationaryAffine.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| StationaryDenominator.pull_inverse InterpretationLaws.complex StationaryDenominator.first_affine (by decide)

/-- The resultant split covers the entire stated source domain. -/
theorem rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten []
      [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtStationaryAffine, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation] .real := by
  let env : String → ℝ := fun s => if s = "p" then -(3 / 2) else if s = "n" then 1 / 2
    else if s = "b" then 3 else if s = "c" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, env] at ⊢
    exact ⟨fun k h => odd_half_ne_int 1 (by decide) (by norm_num) k h,
      fun k h => odd_half_ne_int (-3) (by decide) (by norm_num) k h⟩
  · filter_upwards [sample_real, affine_real] with u hv ha
    read_chart [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, env, hv, ha, hv.ne', ha.ne'] at ⊢
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtStationaryAffine, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtStationaryAffine, AffineQuadraticOrderLowering.stationaryRule,
        AffineQuadraticOrderLowering.stationaryTest, AffineQuadraticReciprocals.v, AffineQuadraticReciprocals.i, v, z, e, he] at ⊢
    · let R := env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") + env "a" * env "e" ^ 2
      by_cases hr : R = 0
      · dsimp only [R] at hr
        refine ⟨rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation, tests111, rootTest, hr, he] at ⊢
      · have hR : env "a" * env "e" ^ 2 + env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") ≠ 0 := by
          intro hz
          apply hr
          dsimp [R]
          linear_combination hz
        refine ⟨rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, hR] at ⊢

/-- The resultant split covers the entire stated source domain. -/
theorem rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten []
      [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtStationaryAffine, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation] .complex := by
  let env : String → ℂ := fun s => if s = "p" then -(3 / 2) else if s = "n" then 1 / 2
    else if s = "b" then 3 else if s = "c" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, env] at ⊢
    exact ⟨odd_half_ne_int 1 (by decide) (by norm_num), odd_half_ne_int (-3) (by decide) (by norm_num)⟩
  · filter_upwards [sample_complex, affine_complex] with u hv ha
    read_chart [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAsWritten, rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, env, hv, ha, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero ha] at ⊢
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtStationaryAffine, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtStationaryAffine, AffineQuadraticOrderLowering.stationaryRule,
        AffineQuadraticOrderLowering.stationaryTest, AffineQuadraticReciprocals.v, AffineQuadraticReciprocals.i, v, z, e, he] at ⊢
    · let R := env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") + env "a" * env "e" ^ 2
      by_cases hr : R = 0
      · dsimp only [R] at hr
        refine ⟨rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansionAtSharedRootByCancellation, tests111, rootTest, hr, he] at ⊢
      · have hR : env "a" * env "e" ^ 2 + env "c" * env "d" ^ 2 + -(env "b" * env "d" * env "e") ≠ 0 := by
          intro hz
          apply hr
          dsimp [R]
          linear_combination hz
        refine ⟨rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_03Rule111LinearPowerTimesQuadraticPowerOverLinearExpansion, hR] at ⊢

/-- Lower the quadratic order without using the resultant. -/
def rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder : CalculusRule :=
  AffineQuadraticOrderLowering.lowerRule rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction true

theorem rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder_holds_real :
    rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder.HoldsForAllExponents .real :=
  AffineQuadraticOrderLowering.lower_sound InterpretationLaws.real true

/-- At zero first-affine slope, extract its stationary power. -/
def rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine : CalculusRule :=
  AffineQuadraticOrderLowering.stationaryRule rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction true

theorem rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine_holds_real :
    rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine.HoldsForAllExponents .real :=
  AffineQuadraticOrderLowering.stationary_sound InterpretationLaws.real true

theorem rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine_holds_complex :
    rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| AffineQuadraticOrderLowering.stationary_sound InterpretationLaws.complex true

/-- The written negative order excludes the only moving-chart order divisor. -/
theorem rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder] .real := by
  let env : String → ℝ := fun s => if s = "m" then -6 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, env] at ⊢
  · filter_upwards [sample_real, affine_real] with t hv ha
    read_chart [rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hv, ha, hv.ne', ha.ne'] at ⊢
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, AffineQuadraticOrderLowering.stationaryRule,
        AffineQuadraticOrderLowering.stationaryTest, AffineQuadraticReciprocals.v, AffineQuadraticReciprocals.i, v, z, e, he] at ⊢
    · have hneg := ht.1 (.gt (z 0) (add (add m (mul (z 2) p)) (z 3))) (by simp [rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten])
      read_chart [v] at hneg
      have hord : env "m" + 2 * env "p" + 1 ≠ 0 := by
        intro hz
        linarith
      refine ⟨rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder, AffineQuadraticOrderLowering.lowerRule,
        AffineQuadraticOrderLowering.regularTest, AffineQuadraticOrderLowering.divisor,
        AffineQuadraticOrderLowering.order, AffineQuadraticReciprocals.v, AffineQuadraticReciprocals.i,
        AffineQuadraticReciprocals.add, AffineQuadraticReciprocals.mul, he, hord] at ⊢

theorem rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder_holds_complex :
    rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| AffineQuadraticOrderLowering.lower_sound InterpretationLaws.complex true

/-- The written negative order excludes the only moving-chart order divisor. -/
theorem rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder] .complex := by
  let env : String → ℂ := fun s => if s = "m" then -6 else if s = "b" then 3 else if s = "c" then 2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, env] at ⊢
  · filter_upwards [sample_complex, affine_complex] with t hv ha
    read_chart [rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReduction, env, hv, ha, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero ha] at ⊢
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAtStationaryAffine, AffineQuadraticOrderLowering.stationaryRule,
        AffineQuadraticOrderLowering.stationaryTest, AffineQuadraticReciprocals.v, AffineQuadraticReciprocals.i, v, z, e, he] at ⊢
    · have hneg := ht.1 (.gt (z 0) (add (add m (mul (z 2) p)) (z 3))) (by simp [rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionAsWritten])
      read_chart [v] at hneg
      have hord : env "m" + 2 * env "p" + 1 ≠ 0 := by
        intro hz
        have hre := congrArg Complex.re hz
        norm_num [Complex.add_re, Complex.mul_re] at hre hneg
        linarith
      refine ⟨rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule058LinearPowerTimesLinearTimesQuadraticPowerReductionByLoweringQuadraticOrder, AffineQuadraticOrderLowering.lowerRule,
        AffineQuadraticOrderLowering.regularTest, AffineQuadraticOrderLowering.divisor,
        AffineQuadraticOrderLowering.order, AffineQuadraticReciprocals.v, AffineQuadraticReciprocals.i,
        AffineQuadraticReciprocals.add, AffineQuadraticReciprocals.mul, he, hord] at ⊢

end OSR.Rubi
