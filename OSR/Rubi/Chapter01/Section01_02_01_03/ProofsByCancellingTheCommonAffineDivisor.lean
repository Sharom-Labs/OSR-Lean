module

public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsOfTrinomialReductionsAtProportionalLinears
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
public import OSR.Toolkit.RaisingAtSharedQuadraticRoot
public import OSR.Toolkit.AffineQuadraticResonance
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Cancel the affine divisor by lowering the original quadratic power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology
open OSR.Toolkit.RaisingAtSharedQuadraticRoot (rootTest v z add mul x quad e p)
open OSR.Toolkit.AffineQuadraticResonance (secondFactor common_root_factor)

namespace CofactorCancellation

abbrev affineWeight : Expr := .pow (add (v "f") (mul (v "g") x)) (v "n")
abbrev weight := mul affineWeight (.pow quad (add p (z (-1))))
abbrev residual := mul weight (mul secondFactor (.pow (.pow e (z 2)) (z (-1))))

end CofactorCancellation

/-- Remove the affine divisor through the common-root factorization. The other
    affine base and the branch of the quadratic power are preserved. -/
def rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation : CalculusRule :=
  { rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted with
    id := rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction.id ++ "ByCofactorCancellation"
    conditions := [rootTest, .ne e (z 0)]
    result := v "I1"
    integrals := [("I1", CofactorCancellation.residual)] }

private theorem cofactor_cancel_sound {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation.conditions rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation.body rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation.result rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation) rfl (by decide) fun env hc t hF => ?_
  simp only [rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction, rootTest, CofactorCancellation.residual, CofactorCancellation.weight,
    CofactorCancellation.affineWeight, secondFactor, v, z, add, mul, quad, x, p, e] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, ite_true]
  read_rule
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨hr, he⟩ := hc
  obtain ⟨⟨hn, hp⟩, hA⟩ := hF
  have hQ := L.pow.ne_zero _ _ hp
  have hp' := L.pow.defined_add_int (-1) hp
  have hval := L.pow.pow_sub_one p hQ
  have hF := common_root_factor (by linear_combination hr : c*d^2 - b*d*e + a*e^2 = 0) t
  simp only [OSR.Toolkit.AffineQuadraticResonance.affineValue, OSR.Toolkit.AffineQuadraticResonance.quadraticValue,
    OSR.Toolkit.AffineQuadraticResonance.secondFactorValue] at hF
  norm_num at hp'
  simp [hn, hp', he, IsDifferentiableTerm]
  rw [show p + -1 = p - 1 by ring, hval]
  generalize a + b * t + c * t ^ 2 = Q at hQ hF ⊢
  generalize d + e * t = A at hA hF ⊢
  generalize b * e + -(c * d) + c * e * t = B at hF ⊢
  field_simp [hQ, hA, he]
  linear_combination -P.pow (f + g * t) n * P.pow Q p * hF

theorem rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation_holds_real : rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (cofactor_cancel_sound InterpretationLaws.real)

theorem rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation_holds_complex : rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (cofactor_cancel_sound InterpretationLaws.complex)

local macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one])

private def cofactorSample {K : Type} [Field K] (s : String) : K :=
  if s = "b" then 3 else if s = "c" then 2 else if s = "n" then -2 else if s = "p" then -1 else 1

private theorem sample_real : ∀ᶠ u : ℝ in 𝓝 0, 0 < 1 + u ∧ 0 < 1 + 3*u + 2*u^2 := by
  have hL : ContinuousAt (fun u : ℝ => 1 + u) 0 := by fun_prop
  have hQ : ContinuousAt (fun u : ℝ => 1 + 3*u + 2*u^2) 0 := by fun_prop
  exact (hL.eventually (lt_mem_nhds (by norm_num))).and (hQ.eventually (lt_mem_nhds (by norm_num)))

private theorem sample_complex : ∀ᶠ u : ℂ in 𝓝 0,
    1 + u ∈ Complex.slitPlane ∧ 1 + 3*u + 2*u^2 ∈ Complex.slitPlane := by
  have hL : ContinuousAt (fun u : ℂ => 1 + u) 0 := by fun_prop
  have hQ : ContinuousAt (fun u : ℂ => 1 + 3*u + 2*u^2) 0 := by fun_prop
  exact (hL.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))).and
    (hQ.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp)))

theorem rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted [] [rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation] .real := by
  refine ⟨by simp, ?_, ⟨.none, cofactorSample, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · real_defined [rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, cofactorSample, CoverageReading.real, intValue?_eq_some_iff,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [sample_real] with u hu
    obtain ⟨hL, hQ⟩ := hu
    real_defined [rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction, cofactorSample, CoverageReading.real, Function.update,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hL, hQ, hL.ne', hQ.ne']
  · intro E _ env t ht
    refine ⟨rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation, by simp, ?_, ht.2⟩
    intro c hc
    apply ht.1 c
    simp only [rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp [rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rootTest, z, add, mul]
    · simp [rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, z]

theorem rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted [] [rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation] .complex := by
  refine ⟨by simp, ?_, ⟨.none, cofactorSample, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · complex_defined [rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, cofactorSample, CoverageReading.complex, intValue?_eq_some_iff,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [sample_complex] with u hu
    obtain ⟨hL, hQ⟩ := hu
    complex_defined [rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReduction, cofactorSample, CoverageReading.complex, Function.update,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hL, hQ, Complex.slitPlane_ne_zero hL, Complex.slitPlane_ne_zero hQ]
  · intro E _ env t ht
    refine ⟨rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation, by simp, ?_, ht.2⟩
    intro c hc
    apply ht.1 c
    simp only [rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionByCofactorCancellation, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simp [rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, rootTest, z, add, mul]
    · simp [rubi01_02_01_03Rule068LinearPowerTimesQuadraticPowerOverLinearReductionAsPrinted, z]

end OSR.Rubi
