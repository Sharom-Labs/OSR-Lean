module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules025To026
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.EvenSlopeIntegralAbs
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Rubi.Chapter04.Section04_01_12.ProofsCosineIntegralAtPositiveArgument
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `CosIntegral[|d x^n|]/n` agrees with the printed real formula where
`d x^n > 0` and works on the other real components as well, by evenness of cos. -/
def rubi04_01_12Rule026CosOfXPowerOverXClosedFormWithAbsoluteArgument : CalculusRule :=
  { rubi04_01_12Rule026CosOfXPowerOverXClosedForm with
    id := "integration.rubi04_01_12Rule026CosOfXPowerOverXClosedFormWithAbsoluteArgument"
    result := .app2 .mul (.head ⟨"rubi1", "CosIntegral"⟩ (.args
      [.app1 .abs (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))])) (.pow (.var "n") (.int (-1)))
  }

noncomputable def rubi04_01_12Rule026CosOfXPowerOverXClosedFormWithAbsoluteArgument.heads : List HeadSemantics :=
  rubi04_01_12Rule026CosOfXPowerOverXClosedForm.heads

theorem rubi04_01_12Rule026CosOfXPowerOverXClosedFormWithAbsoluteArgument_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule026CosOfXPowerOverXClosedFormWithAbsoluteArgument.heads
      rubi04_01_12Rule026CosOfXPowerOverXClosedFormWithAbsoluteArgument .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule026CosOfXPowerOverXClosedFormWithAbsoluteArgument.heads,
    rubi04_01_12Rule026CosOfXPowerOverXClosedForm.heads, Heads.cosIntegral], fun E hE env hc t hF => ?_⟩
  let K := PowerDerivativeLaws.realWithHeads E
  have chi := Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head
    (by simp [rubi04_01_12Rule026CosOfXPowerOverXClosedFormWithAbsoluteArgument.heads,
      rubi04_01_12Rule026CosOfXPowerOverXClosedForm.heads]))
  simp [rubi04_01_12Rule026CosOfXPowerOverXClosedFormWithAbsoluteArgument, rubi04_01_12Rule026CosOfXPowerOverXClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    chi.head, chi.dom, K.pow_neg_one] at hc hF ⊢
  generalize env "d" = d, env "n" = n at *
  have hp : ∀ᶠ x in 𝓝 t, (PowerExtension.realWithHeads E).powDefined x n := hF.1
  let z : ℝ → ℝ := fun x => d * (PowerExtension.realWithHeads E).pow x n
  have hz : ∀ᶠ x in 𝓝 t, z x ≠ 0 := hp.mono fun _ h => mul_ne_zero hc.1 ((PowerAlgebraLaws.real_with_heads E).ne_zero _ _ h)
  let ca := chi.of_abs_arguments Real.cos_neg
  have t0 := K.ne_zero _ _ hp.self_of_nhds
  have dz : HasDerivAt z (n * t⁻¹ * z t) t :=
    ((K.hasDerivAt_pow_div hp.self_of_nhds).const_mul d).congr_deriv (by dsimp [z]; ring)
  have harg : ∀ᶠ x in 𝓝 t, 0 < |z x| := hz.mono fun _ h => abs_pos.mpr h
  obtain ⟨G', hG, hG'⟩ := ca.deriv _ hz.self_of_nhds
  refine ⟨⟨⟨⟨hp, Eventually.of_forall fun _ => trivial⟩, harg⟩, .inl hc.2⟩, ?_⟩
  change HasDerivAt (fun u => Heads.realCosIntegral |z u| * n⁻¹) (Real.cos (z t) * t⁻¹) t
  refine ((hG.comp t dz).mul_const n⁻¹).congr_deriv ?_
  change G' * z t = Real.cos (z t) at hG'
  rw [← hG']
  field_simp [hc.2]

local notation "WrittenCi" => rubi04_01_12Rule026CosOfXPowerOverXClosedForm

private def negativeCiSample (s : String) : ℝ := if s = "d" then -1 else 2

private theorem negative_ci_source (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt (WrittenCi) negativeCiSample 1 := by
  have K := PowerDerivativeLaws.realWithHeads E
  have hp : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := Ioi_mem_nhds one_pos
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi04_01_12Rule026CosOfXPowerOverXClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, negativeCiSample]
  · filter_upwards [hp] with v hv
    simpa [CoverageReading.real, rubi04_01_12Rule026CosOfXPowerOverXClosedForm, DefinedWithPowers,
      evalWithPowers, negativeCiSample, pow_defined_iff_real, K.pow_neg_one, hv] using (show RealPowerIsDefined v 2 ∧ (v ≠ 0 ∨ RealPowerIsDefined v (-1)) from ⟨.inl hv, .inl hv.ne'⟩)

/-- At `d=-1`, `n=2`, `x=1` the source is regular but the written real Ci has no value. -/
theorem rubi04_01_12Rule026CosOfXPowerOverXClosedForm_not_holds_real :
    ¬ (WrittenCi).HoldsForAllExponentsWithHeads rubi04_01_12Rule026CosOfXPowerOverXClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real _ h.1
  have hS := negative_ci_source E
  refine not_holdsOnDomain_of_closed_form_undefined (r := (WrittenCi)) rfl negativeCiSample 1 hS.1 hS.2 ?_ (h.2 E hE)
  intro hD
  have hh := rubi04_01_12Rule026CosOfXPowerOverXClosedFormAtPositiveArgument_result_argument_positive E hE _ hD
  change (0 : ℝ) < (-1) * (1 : ℝ) ^ (2 : ℝ) at hh
  norm_num at hh

/-- The absolute-argument result covers every written real source point. -/
theorem rubi04_01_12Rule026CosOfXPowerOverXClosedForm_covered_by_variants_real :
    (WrittenCi).CoveredByVariants rubi04_01_12Rule026CosOfXPowerOverXClosedForm.heads
      [rubi04_01_12Rule026CosOfXPowerOverXClosedFormWithAbsoluteArgument] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real _ Section08_04.cosIntegral_allHeadsHaveMeaning_real
    exact ⟨E, negativeCiSample, 1, hE, negative_ci_source E⟩
  · intro E _ env t h
    exact ⟨rubi04_01_12Rule026CosOfXPowerOverXClosedFormWithAbsoluteArgument, List.mem_singleton_self _, h⟩

end OSR.Rubi
