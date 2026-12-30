module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsOfWrittenAlignedAffineDiscriminants
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.AffineQuadraticOrderLowering
import OSR.Toolkit.AffineSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # A centered affine coordinate instead of a discriminant divisor

For nonzero slope, the coordinate `y=d+ex` removes the linear term in the
quadratic. Transfer each power by equality of its base, without factoring
the principal power or making an assumption on the sign of the slope.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open AffineQuadraticReciprocals (sourceBody line quad v i add mul inv sq)

namespace CenteredAffineCoordinate

abbrev coordinate := line (v "d") (v "e")
abbrev originalQuadratic := quad (v "b")
abbrev centeredQuadratic := add (mul CenteredAffineQuadraticWithResultant.sep (inv (sq (v "e"))))
  (mul (mul (v "c") (inv (sq (v "e")))) (sq (v "x")))
abbrev movingConditions : List Condition :=
  [AlignedAffineQuadraticSelectors.alignedTest, .ne (v "e") (i 0)]
abbrev movingResidual := mul (.pow (v "x") (v "m")) (.pow centeredQuadratic (v "p"))
abbrev jacobian := mul (i 1) (inv (v "e"))

end CenteredAffineCoordinate

open CenteredAffineCoordinate

/-- Center the quadratic in the moving coordinate while preserving both powers. -/
def rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionOnCenteredAffineCoordinate : CalculusRule :=
  { rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted with
    id := rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction.id ++ "OnCenteredAffineCoordinate"
    shape := .antiderivSubst
    result := mul jacobian (v "I1")
    integrals := [("I1", movingResidual)]
    substs := [("I1", coordinate)]
    conditions := movingConditions }

/-- Pull out the unchanged affine power when the affine base is constant. -/
def rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAtStationaryAffine : CalculusRule :=
  AffineQuadraticOrderLowering.stationaryRule rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction false

private theorem centered_coordinate_holds {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" movingConditions (sourceBody originalQuadratic none)
      (mul jacobian (v "I1")) [("I1", movingResidual)] [("I1", coordinate)] := by
  refine substitutionHoldsForAllExponents_affine L.pow "d" "e" ?_ ?_
  · intro env hc
    have he := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    simpa [v, i, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using he
  · intro env hc he t
    have ha := hc _ List.mem_cons_self
    have hal : 2 * env "d" * env "c" = env "b" * env "e" := by
      have h := ha.2.2
      simp [AlignedAffineQuadraticSelectors.alignedTest, CenteredAffineQuadraticWithResultant.aligned,
        CenteredAffineQuadraticWithResultant.a, CenteredAffineQuadraticWithResultant.b,
        CenteredAffineQuadraticWithResultant.c, CenteredAffineQuadraticWithResultant.d,
        CenteredAffineQuadraticWithResultant.e, CenteredAffineQuadraticWithResultant.z, v, i, add, mul,
        evalWithPowers] at h
      linear_combination h
    have hs : DefinedWithPowers I P (Function.update env "x" (env "d" + env "e" * t))
        CenteredAffineQuadraticWithResultant.sep := by
      simp [CenteredAffineQuadraticWithResultant.sep, CenteredAffineQuadraticWithResultant.a,
        CenteredAffineQuadraticWithResultant.c, CenteredAffineQuadraticWithResultant.d,
        CenteredAffineQuadraticWithResultant.e, CenteredAffineQuadraticWithResultant.z, v, i, add, mul,
        DefinedWithPowers, Expr.closed, L.pow.pow_two, evalWithPowers]
    have hsep : evalWithPowers I P (Function.update env "x" (env "d" + env "e" * t))
        CenteredAffineQuadraticWithResultant.sep =
          env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 := by
      simp [CenteredAffineQuadraticWithResultant.sep, CenteredAffineQuadraticWithResultant.a,
        CenteredAffineQuadraticWithResultant.c, CenteredAffineQuadraticWithResultant.d,
        CenteredAffineQuadraticWithResultant.e, CenteredAffineQuadraticWithResultant.z, v, i, add, mul,
        evalWithPowers, L.pow.pow_two]
      linear_combination -(env "d") * hal
    exact EqualValues.app2 .mul
      (EqualValues.pow EqualValues.of_linear_substitution (EqualValues.var (by simp)) id)
      (EqualValues.pow (EqualValues.quadratic_of_affine_substitution L.pow he hs hal hsep)
        (EqualValues.var (by simp)) id)

theorem rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionOnCenteredAffineCoordinate_holds_real :
    rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionOnCenteredAffineCoordinate.HoldsForAllExponents .real :=
  centered_coordinate_holds InterpretationLaws.real

theorem rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAtStationaryAffine_holds_real :
    rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAtStationaryAffine.HoldsForAllExponents .real :=
  AffineQuadraticOrderLowering.stationary_sound InterpretationLaws.real false

theorem rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionOnCenteredAffineCoordinate_holds_complex :
    rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionOnCenteredAffineCoordinate.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| centered_coordinate_holds InterpretationLaws.complex

theorem rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAtStationaryAffine_holds_complex :
    rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAtStationaryAffine.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| AffineQuadraticOrderLowering.stationary_sound InterpretationLaws.complex false

private def sample {K : Type} [Ring K] (s : String) : K :=
  if s = "b" then 2 else if s = "m" then -2 else 1

private theorem sample_real : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1+t ∧ 0 < 1+2*t+t^2 := by
  have hA : ContinuousAt (fun t : ℝ => 1+t) 0 := by fun_prop
  have hQ : ContinuousAt (fun t : ℝ => 1+2*t+t^2) 0 := by fun_prop
  exact (hA.eventually (lt_mem_nhds (by norm_num))).and (hQ.eventually (lt_mem_nhds (by norm_num)))

private theorem sample_complex : ∀ᶠ t : ℂ in 𝓝 0,
    1+t ∈ Complex.slitPlane ∧ 1+2*t+t^2 ∈ Complex.slitPlane := by
  have hA : ContinuousAt (fun t : ℂ => 1+t) 0 := by fun_prop
  have hQ : ContinuousAt (fun t : ℂ => 1+2*t+t^2) 0 := by fun_prop
  exact (hA.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num))).and
    (hQ.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num)))

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.complexWithHeads, PowerExtension.real, PowerExtension.complex, Expr.closed, Expr.variesWith,
    Expr.varList, CalculusRule.residualIntegralHoles, CalculusRule.varyingVariables, PrincipalDomain.complex,
    intValue?_eq_some_iff, Function.update, Real.rpow_natCast, Complex.cpow_natCast,
    AlignedAffineQuadraticSelectors.alignedTest, AlignedAffineQuadraticSelectors.writtenOrder,
    AlignedAffineQuadraticSelectors.halfIntegral, AlignedAffineQuadraticSelectors.resonanceIntegral,
    AlignedAffineQuadraticSelectors.halfOrder, AlignedAffineQuadraticSelectors.z,
    AlignedAffineQuadraticSelectors.m, AlignedAffineQuadraticSelectors.p,
    CenteredAffineQuadraticWithResultant.aligned, CenteredAffineQuadraticWithResultant.d,
    CenteredAffineQuadraticWithResultant.b, CenteredAffineQuadraticWithResultant.c,
    CenteredAffineQuadraticWithResultant.e, CenteredAffineQuadraticWithResultant.z, v, i, add, mul] $loc)

/-- The stationary and centered-coordinate charts cover the original selectors. -/
theorem rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted [] [rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAtStationaryAffine, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionOnCenteredAffineCoordinate] .real := by
  refine ⟨by simp, ?_, ⟨.none, sample, (0 : ℝ), by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted, sample] at ⊢
  · filter_upwards [sample_real] with t ht
    obtain ⟨hd, hq⟩ := ht
    read_chart [rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction, sample, hd, hq, hd.ne', hq.ne'] at ⊢
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨_, List.mem_cons_self, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAtStationaryAffine, AffineQuadraticOrderLowering.stationaryRule,
        AffineQuadraticOrderLowering.stationaryTest, he] at ⊢
    · have ha := ht.1 AlignedAffineQuadraticSelectors.alignedTest (by simp [rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted])
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionOnCenteredAffineCoordinate, movingConditions, he] at ⊢
      read_chart [movingConditions] at ha
      exact ha

/-- The stationary and centered-coordinate charts cover the original selectors. -/
theorem rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted [] [rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAtStationaryAffine, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionOnCenteredAffineCoordinate] .complex := by
  refine ⟨by simp, ?_, ⟨.none, sample, (0 : ℂ), by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted, sample] at ⊢
  · filter_upwards [sample_complex] with t ht
    obtain ⟨hd, hq⟩ := ht
    read_chart [rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReduction, sample, hd, hq, Complex.slitPlane_ne_zero hd, Complex.slitPlane_ne_zero hq] at ⊢
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨_, List.mem_cons_self, ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAtStationaryAffine, AffineQuadraticOrderLowering.stationaryRule,
        AffineQuadraticOrderLowering.stationaryTest, he] at ⊢
    · have ha := ht.1 AlignedAffineQuadraticSelectors.alignedTest (by simp [rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionAsPrinted])
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_, ht.2⟩
      read_chart [rubi01_02_01_02Rule021LinearPowerTimesQuadraticPowerReductionOnCenteredAffineCoordinate, movingConditions, he] at ⊢
      read_chart [movingConditions] at ha
      exact ha

end OSR.Rubi
