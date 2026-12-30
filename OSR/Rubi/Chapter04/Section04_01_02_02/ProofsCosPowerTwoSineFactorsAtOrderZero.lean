module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
public import OSR.Toolkit.RationalHalfAngle
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Singular written divisors in the two-factor sine reduction -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sample {K : Type} [Ring K] (v : String) : K :=
  if v = "e" then 0 else if v = "m" then 2 else if v = "p" ∨ v = "d" ∨ v = "n" then -1 else 1

local macro "defined_at_sample" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, sample, ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, Function.update, evalWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, Expr.closed,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, assignmentWithIntegralValues,
    FieldInterpretation.real, FieldInterpretation.complex, PowerExtension.real, PowerExtension.complex,
    Real.rpow_neg_one, Real.rpow_two, Complex.cpow_neg_one, Complex.cpow_two])

def sineReductionShiftedOrder (v : String) : Expr :=
  .app2 .add (.var v) (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1))))

def sineReductionTotalOrder : Expr := .app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")

def sineReductionFinalSelector : Expr := .app2 .add
  (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "n"))
  (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1))

/-- The reduction with the Rubi order and coefficient selectors. -/
def rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted : CalculusRule :=
  { rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction with
    id := "integration.rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
      .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .int (sineReductionShiftedOrder "m"), .gt (sineReductionShiftedOrder "m") (.int 0), .ge (.var "n") (.int (-1)),
      .or (.nint (sineReductionShiftedOrder "n")) (.or (.ge (.int 0) (sineReductionShiftedOrder "n")) (.ge (.var "n") (.var "m"))),
      .or (.nint sineReductionTotalOrder) (.or (.ge sineReductionTotalOrder (.int 0)) (.ge (.int 0) sineReductionFinalSelector))] }

/-- At the regular source point `x=0`, `m=2`, `n=p=-1` makes the written divisor vanish. -/
theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted_not_holds_real : ¬ rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted) rfl ?_ sample (0 : ℝ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro c hc
    simp only [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      defined_at_sample [sineReductionShiftedOrder, sineReductionTotalOrder, sineReductionFinalSelector, Complex.inv_def,
        show ∃ j : ℤ, (-2 : ℝ) = ↑j from ⟨-2, by norm_num⟩,
        show ∃ j : ℤ, (1 : ℝ) = ↑j from ⟨1, by norm_num⟩]
  · have hc : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos x ≠ 0 := Real.continuous_cos.continuousAt.eventually_ne (by simp)
    have hplus : ContinuousAt (fun x : ℝ => 1 + Real.sin x) 0 := by fun_prop
    have hminus : ContinuousAt (fun x : ℝ => 1 + -Real.sin x) 0 := by fun_prop
    have hp : ∀ᶠ x in 𝓝 (0 : ℝ), 1 + Real.sin x ≠ 0 := hplus.eventually_ne (by simp)
    have hm : ∀ᶠ x in 𝓝 (0 : ℝ), 1 + -Real.sin x ≠ 0 := hminus.eventually_ne (by simp)
    filter_upwards [hc, hp, hm] with x hx hp hm
    defined_at_sample [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction, hx, hp, hm,
      show ∃ j : ℤ, (2 : ℝ) = ↑j from ⟨2, by norm_num⟩,
      show ∃ j : ℤ, (-1 : ℝ) = ↑j from ⟨-1, by norm_num⟩]
  · intro Φ
    defined_at_sample [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction]

/-- At the regular source point `x=0`, `m=2`, `n=p=-1` makes the written divisor vanish. -/
theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted_not_holds_complex : ¬ rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted) rfl ?_ sample (0 : ℂ) ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    rfl
  · intro c hc
    simp only [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      defined_at_sample [sineReductionShiftedOrder, sineReductionTotalOrder, sineReductionFinalSelector, Complex.inv_def,
        show ∃ j : ℤ, (-2 : ℂ) = ↑j from ⟨-2, by norm_num⟩,
        show ∃ j : ℤ, (1 : ℂ) = ↑j from ⟨1, by norm_num⟩]
  · have hc : ∀ᶠ x in 𝓝 (0 : ℂ), Complex.cos x ≠ 0 := Complex.continuous_cos.continuousAt.eventually_ne (by simp)
    have hplus : ContinuousAt (fun x : ℂ => 1 + Complex.sin x) 0 := by fun_prop
    have hminus : ContinuousAt (fun x : ℂ => 1 + -Complex.sin x) 0 := by fun_prop
    have hp : ∀ᶠ x in 𝓝 (0 : ℂ), 1 + Complex.sin x ≠ 0 := hplus.eventually_ne (by simp)
    have hm : ∀ᶠ x in 𝓝 (0 : ℂ), 1 + -Complex.sin x ≠ 0 := hminus.eventually_ne (by simp)
    filter_upwards [hc, hp, hm] with x hx hp hm
    defined_at_sample [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction, hx, hp, hm,
      show ∃ j : ℤ, (2 : ℂ) = ↑j from ⟨2, by norm_num⟩,
      show ∃ j : ℤ, (-1 : ℂ) = ↑j from ⟨-1, by norm_num⟩]
  · intro Φ
    defined_at_sample [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction]

local macro "coverage_at_sample" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [CoverageReading.real, CoverageReading.complex, PowerExtension.realWithHeads, PowerExtension.complexWithHeads,
    FieldInterpretation.withHeadInterpretation,$ts,*, sample, ConditionHoldsWithPowers, DefinedWithPowers, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, Function.update, evalWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, Expr.closed,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, assignmentWithIntegralValues,
    FieldInterpretation.real, FieldInterpretation.complex, PowerExtension.real, PowerExtension.complex,
    Real.rpow_neg_one, Real.rpow_two, Complex.cpow_neg_one, Complex.cpow_two])

/-- Rational half-angle substitution without splitting any source power base. -/
def rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionWithHalfAngleSubstitution : CalculusRule :=
  { rationalHalfAngleRule rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction (fun c s =>
      .app2 .mul
        (.app2 .mul (.pow (.app2 .mul (.var "g") c) (.var "p"))
          (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") s)) (.var "m")))
        (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") s)) (.var "n"))) with
    id := rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.id ++ "WithHalfAngleSubstitution" }

private theorem cosine_with_affine_sine_half_angle_holds {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionWithHalfAngleSubstitution.conditions
      rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionWithHalfAngleSubstitution.body
      rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionWithHalfAngleSubstitution.result
      rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionWithHalfAngleSubstitution.integrals
      rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionWithHalfAngleSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionWithHalfAngleSubstitution, rationalHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction] at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hcos : I.cos (e+f*x) = I.cos u^2 - I.sin u^2 := by
    rw [← hu, L.fn.cos_two]
    linear_combination -(L.fn.sq u)
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hC : I.cos (e+f*x) ≠ 0 := right_ne_zero_of_mul
    (L.pow.ne_zero _ _ hx.1.1)
  have hC' : I.cos u^2 - I.sin u^2 ≠ 0 := hcos ▸ hC
  have H := rational_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) hC' hf
  obtain ⟨hB, hQ, hCeq, hSeq, hDy, hDy0⟩ := H
  dsimp [u] at hCeq hSeq hDy hDy0 hQ hB hcos hsin
  simp only [hCeq, hSeq, ← hcos, ← hsin, one_mul]
  refine ⟨hB, ⟨hQ, ⟨⟨hQ, hx.1.1⟩, hQ, hx.1.2⟩, hQ, hx.2⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + ((I.cos u + I.sin u) * (I.cos u + -I.sin u)⁻¹)^2 = q at hQ ⊢
  field_simp

/-- The rational chart preserves the source power bases over the reals. -/
theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionWithHalfAngleSubstitution_holds_real : rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionWithHalfAngleSubstitution.HoldsForAllExponents .real :=
  cosine_with_affine_sine_half_angle_holds InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

/-- The same chart works on complex power domains without distributing either power. -/
theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionWithHalfAngleSubstitution_holds_complex :
    rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionWithHalfAngleSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  cosine_with_affine_sine_half_angle_holds InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex


/-- A zero slope leaves both powered factors constant on the original source. -/
def rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase : CalculusRule :=
  { rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction with
    id := rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.id ++ "AtConstantPhase"
    conditions := [.eq (.var "f") (.int 0)]
    shape := .antideriv
    integrals := []
    result := .app2 .mul (.var "x") rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction.body }

theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase_holds_real : rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase.HoldsForAllExponents .real := by
  change rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction, evalWithPowers, Function.update]

theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase_holds_complex : rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase.HoldsForAllExponents .complex := by
  change rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex (HasValueOffCuts _ _ PrincipalDomain.complex rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase.varyingVariables) (ConditionHoldsWithPrincipalValues _ _ PrincipalDomain.complex) rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.complex, evalWithPowers] at hf
    simp [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction, evalWithPowers, Function.update]

private theorem cosine_source_real (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted sample 0 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      coverage_at_sample [sineReductionShiftedOrder, sineReductionTotalOrder, sineReductionFinalSelector, Complex.inv_def,
        show ∃ j : ℤ, (-2 : ℝ) = ↑j from ⟨-2, by norm_num⟩,
        show ∃ j : ℤ, (1 : ℝ) = ↑j from ⟨1, by norm_num⟩]
  · have hc : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos x ≠ 0 := Real.continuous_cos.continuousAt.eventually_ne (by simp)
    have hplus : ContinuousAt (fun x : ℝ => 1 + Real.sin x) 0 := by fun_prop
    have hminus : ContinuousAt (fun x : ℝ => 1 + -Real.sin x) 0 := by fun_prop
    have hp : ∀ᶠ x in 𝓝 (0 : ℝ), 1 + Real.sin x ≠ 0 := hplus.eventually_ne (by simp)
    have hm : ∀ᶠ x in 𝓝 (0 : ℝ), 1 + -Real.sin x ≠ 0 := hminus.eventually_ne (by simp)
    filter_upwards [hc, hp, hm] with x hx hp hm
    coverage_at_sample [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction, hx, hp, hm,
      show ∃ j : ℤ, (2 : ℝ) = ↑j from ⟨2, by norm_num⟩,
      show ∃ j : ℤ, (-1 : ℝ) = ↑j from ⟨-1, by norm_num⟩]

theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted_covered_by_variants_real :
    rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted.CoveredByVariants [] [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionWithHalfAngleSubstitution] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real [] (by simp [AllHeadsHaveMeaning])
    exact ⟨E, sample, 0, hE, cosine_source_real E⟩
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "f")
    · intro env t h hf
      refine ⟨?_, h.2⟩
      intro c hc
      obtain rfl := List.mem_singleton.1 hc
      simp [CoverageReading.real, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        DefinedWithPowers, evalWithPowers, hf]
    · intro env t h hf
      refine ⟨?_, h.2⟩
      intro c hc
      obtain rfl := List.mem_singleton.1 hc
      simp [CoverageReading.real, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        DefinedWithPowers, evalWithPowers, hf]

private theorem cosine_source_complex (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).SourceAt rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted sample 0 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      coverage_at_sample [sineReductionShiftedOrder, sineReductionTotalOrder, sineReductionFinalSelector, Complex.inv_def,
        show ∃ j : ℤ, (-2 : ℂ) = ↑j from ⟨-2, by norm_num⟩,
        show ∃ j : ℤ, (1 : ℂ) = ↑j from ⟨1, by norm_num⟩]
  · have hc : ∀ᶠ x in 𝓝 (0 : ℂ), Complex.cos x ≠ 0 := Complex.continuous_cos.continuousAt.eventually_ne (by simp)
    have hplus : ContinuousAt (fun x : ℂ => 1 + Complex.sin x) 0 := by fun_prop
    have hminus : ContinuousAt (fun x : ℂ => 1 + -Complex.sin x) 0 := by fun_prop
    have hp : ∀ᶠ x in 𝓝 (0 : ℂ), 1 + Complex.sin x ≠ 0 := hplus.eventually_ne (by simp)
    have hm : ∀ᶠ x in 𝓝 (0 : ℂ), 1 + -Complex.sin x ≠ 0 := hminus.eventually_ne (by simp)
    filter_upwards [hc, hp, hm] with x hx hp hm
    coverage_at_sample [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReduction, hx, hp, hm,
      show ∃ j : ℤ, (2 : ℂ) = ↑j from ⟨2, by norm_num⟩,
      show ∃ j : ℤ, (-1 : ℂ) = ↑j from ⟨-1, by norm_num⟩]

theorem rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted_covered_by_variants_complex :
    rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAsPrinted.CoveredByVariants [] [rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionAtConstantPhase, rubi04_01_02_02Rule014CosPowerTimesTwoPowersOfLinearInSinReductionWithHalfAngleSubstitution] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex [] (by simp [AllHeadsHaveMeaning])
    exact ⟨E, sample, 0, hE, cosine_source_complex E⟩
  · intro E _
    apply CoverageReading.coversAt_of_eq_or_ne (fun env => env "f")
    · intro env t h hf
      refine ⟨?_, h.2⟩
      intro c hc
      obtain rfl := List.mem_singleton.1 hc
      simp [CoverageReading.complex, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        DefinedWithPowers, evalWithPowers, hf]
    · intro env t h hf
      refine ⟨?_, h.2⟩
      intro c hc
      obtain rfl := List.mem_singleton.1 hc
      simp [CoverageReading.complex, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        DefinedWithPowers, evalWithPowers, hf]


end OSR.Rubi
