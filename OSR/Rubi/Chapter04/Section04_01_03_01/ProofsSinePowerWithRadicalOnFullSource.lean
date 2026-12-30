module

public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules029To031
public import OSR.Toolkit.RationalHalfAngle
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.Elliptic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sineSourceWitness29 (s : String) : ℝ :=
  if s = "b" then 2 else if s = "c" ∨ s = "A" ∨ s = "B" then 1 else if s = "e" then Real.pi / 6 else 0

/-- Retain only the printed scalar tests. -/
def rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm with
    id := rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm.id ++ "AsPrinted"
    conditions := rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm.conditions.take 3
    excluded := []
    offCutReal := [] }

def rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted.heads : List HeadSemantics := rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm.heads

private theorem sine_source_witness_29 (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted (sineSourceWitness29) 0 := by
  refine ⟨?_, .of_forall fun v => ?_⟩
  · intro c hc
    simp only [rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num [rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm, sineSourceWitness29, Real.sin_pi_div_six, Real.cos_pi_div_six, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]
  · norm_num [rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm, sineSourceWitness29, Real.sin_pi_div_six, Real.cos_pi_div_six, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- The stationary phase is a regular source; the written multiplier divides by its zero slope. -/
theorem rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted_not_holds_real :
    ¬ rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := h.2 E hE
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted) rfl (sineSourceWitness29) 0
    (sine_source_witness_29 E).1 (sine_source_witness_29 E).2 ?_ hr
  norm_num [rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm, sineSourceWitness29, Real.sin_pi_div_six, Real.cos_pi_div_six, Int.reduceNeg, intValue?_eq_some_iff, CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, Expr.closed, Function.update]

/-- Use the original source value as a constant when the phase is stationary. -/
def rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAtConstantPhase : CalculusRule :=
  { rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted with
    id := rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm.id ++ "AtConstantPhase"
    conditions := [.eq (.var "f") (.int 0)]
    result := .app2 .mul (.var "x") rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm.body }

theorem rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAtConstantPhase_holds_real : rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAtConstantPhase.HoldsForAllExponents .real := by
  change rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAtConstantPhase.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAtConstantPhase.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hf := hc _ (List.mem_of_getElem? (i := 0) rfl)
    simp [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      FieldInterpretation.real, evalWithPowers] at hf
    simp [rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm, evalWithPowers, Function.update, hf]
  · intro env v
    simp [rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted, rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm, evalWithPowers, Function.update]

/-- The source denominator excludes sine zeros. -/
def rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormHalfAngleForm : CalculusRule :=
  rationalSineHalfAngleRule rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm fun S =>
    (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") S)) (.pow (.app2 .mul (.pow (.app2 .mul (.var "b") S) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") S)) (.int 2))) (.int (-1))))

private theorem rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormHalfAngleForm_holds_on_real :
    SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
      rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormHalfAngleForm.conditions
      rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormHalfAngleForm.body
      rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormHalfAngleForm.result
      rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormHalfAngleForm.integrals
      rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormHalfAngleForm.substs := by
  let I := FieldInterpretation.real
  let L := InterpretationLaws.real
  refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t ht _ => ?_
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormHalfAngleForm, rationalSineHalfAngleRule] at hc ht ⊢
  slope_values [rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm] at hc ht ⊢
  generalize env "A" = A, env "B" = B, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  have hf : f ≠ 0 := hc
  refine ⟨2*f⁻¹, .of_forall fun x hx => ?_⟩
  let u := 2⁻¹ * (e+f*x)
  have hu : 2*u = e+f*x := by dsimp [u]; ring
  have hsin : I.sin (e+f*x) = 2 * I.sin u * I.cos u := hu ▸ L.fn.sin_two u
  have hs : I.sin (e+f*x) ≠ 0 := by
    intro h
    have hp := hx.1.1.resolve_left (fun ⟨k, hk, _⟩ => (three_halves_ne_int ⟨k, hk⟩))
    exact L.pow.ne_zero _ _ hp (mul_eq_zero.mpr (Or.inr h))

  obtain ⟨hC, hQ, hSeq, hDy, hDy0⟩ := rational_sine_half_angle_values (I.sin u) (I.cos u) f (L.fn.sq u) (hsin ▸ hs) hf
  dsimp only [u, I] at hSeq hDy hDy0 hQ hC hsin
  simp only [hSeq, ← hsin, one_mul]
  refine ⟨hC, ⟨hQ, hQ, ⟨⟨hQ, hx.1.1⟩, hQ, hx.1.2⟩, hx.2⟩, hf, trivial, ?_, hDy0⟩

  rw [hDy]
  generalize 1 + (FieldInterpretation.real.sin (2⁻¹ * (e+f*x)) * (FieldInterpretation.real.cos (2⁻¹ * (e+f*x)))⁻¹)^2 = q at hQ ⊢
  field_simp

theorem rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormHalfAngleForm_holds_real : rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormHalfAngleForm.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormHalfAngleForm_holds_on_real

/-- The rational half-angle chart and its stationary case cover the release source. -/
theorem rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted_covered_by_variants_real :
    rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted.CoveredByVariants rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted.heads [rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAtConstantPhase, rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormHalfAngleForm] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted.heads
      (by simpa [rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedFormAsPrinted.heads, rubi04_01_03_01Rule029LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinClosedForm.heads] using ellipticE_allHeadsHaveMeaning_real)
    exact ⟨E, (sineSourceWitness29), 0, hE, sine_source_witness_29 E⟩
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

end OSR.Rubi
