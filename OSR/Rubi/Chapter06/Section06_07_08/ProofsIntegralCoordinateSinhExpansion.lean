module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.IntegralCoordinateInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules029To030OfXPowerAndPowerOfLinearInLogOfXPowerByExpansion
import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.RetainedComplexCuts
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # Sinh expansion without the coordinate cut at integral extracted orders -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The new integrals use `x` only at the two indicated integral orders.
The cut of the logarithm's argument `c x^n` is retained. -/
def rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower : CalculusRule :=
  { rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion with
    id := "integration.rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower"
    conditions := .int (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n"))) :: .int (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n"))) :: rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.conditions
    offCutComplex := rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.offCutComplex.take 1 }

noncomputable def rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower.heads : List HeadSemantics := rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.heads

theorem rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower.heads rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower.heads, rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.heads]) (fun E => ?_) (.inl rfl) fun E => ?_
  · exact branchCutsAreThin_of_subset (by simp [rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower, rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion])
      (fun env h c hc => h c (by simp [rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower]; tauto)) (rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion_branch_cuts_thin_complex E)
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  have fc := TrigAndExpLaws.complexWithHeads E
  let F' := undefinedOnBranchCutsOf rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower.body rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower.offCutComplex
  have hB (env : String → ℂ) (v : ℂ) (h : DefinedWithPowers I P (Function.update env "x" v) F') :
      DefinedWithPowers I P (Function.update env "x" v) rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.body ∧
      evalWithPowers I P (Function.update env "x" v) F' =
        evalWithPowers I P (Function.update env "x" v) rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.body ∧
      ∀ k, P.powDefined (env "c" * P.pow v (env "n")) k ∧ P.pow (env "c" * P.pow v (env "n")) k =
        I.exp (k * I.ln (env "c" * P.pow v (env "n"))) := by
    obtain ⟨hF, hs⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
    simp [rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower, rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion, evalWithPowers] at hs
    exact ⟨hF, evalWithPowers_undefinedOnBranchCutsOf _ _, fun k => ⟨.inl hs.2,
      (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hs.2) k).trans (by rw [mul_comm]; rfl)⟩⟩
  intro env hc t hF'
  have hG := hF'.mono fun v h => (hB env v h).2.2
  have hF := hF'.mono fun v h => (hB env v h).1
  simp only [rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower, rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion, undefinedAtZerosOf, evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  simp [rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hF ⊢
  have hn : ∀ᶠ v in 𝓝 t, P.powDefined v (env "n") := hF.2.1.1
  have hcs : (∃ k : ℤ, env "r" + -(env "b" * env "d" * env "n") = k) ∧
      (∃ k : ℤ, env "r" + env "b" * env "d" * env "n" = k) := by
    have hm := hc (.int (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")))) (by simp [rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower])
    have hp := hc (.int (.app2 .add (.var "r") (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")))) (by simp [rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower])
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff, neg_mul]
      using And.intro hm hp
  have hp {k : ℂ} (hk : ∃ j : ℤ, k = j) : ∀ᶠ v in 𝓝 t, P.powDefined v k :=
    hn.mono fun v hv => .inr ⟨K.ne_zero _ _ hv, hk⟩
  have hp₁ := hp hcs.1
  have hp₂ := hp hcs.2
  have hu : ∀ k, ∀ᶠ v in 𝓝 t, P.powDefined (env "c" * P.pow v (env "n")) k := fun k => hG.mono fun v h => (h k).1
  have h0 {k : ℂ} (hk : ∀ᶠ v in 𝓝 t, P.powDefined v k) : ∀ᶠ v in 𝓝 t, ¬P.pow v k = 0 :=
    hk.mono fun v h => A.ne_zero _ _ h
  refine ⟨⟨⟨hp₁, hF.1.2⟩, hp₂, hF.1.2⟩, fun Φ H1 H2 => ⟨⟨⟨⟨hF.1.1, hn, hu _⟩, hp₁, (h0 hp₁).mono fun v h => .inl h⟩,
    ⟨hF.1.1, hn, hu _⟩, hp₂, (h0 hp₂).mono fun v h => .inl h⟩, ?_⟩⟩
  exact rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion_result_hasDerivAt_integrand_of_antiderivatives K A fc hF.1.1.self_of_nhds hn.self_of_nhds hG.self_of_nhds
    (K.hasDerivAt_pow_div hp₁.self_of_nhds) rfl (h0 hp₁).self_of_nhds
    (K.hasDerivAt_pow_div hp₂.self_of_nhds) rfl (h0 hp₂).self_of_nhds H1 H2

noncomputable def integralSinhCoordinateEnv (s : String) : ℂ :=
  if s = "i" then -1 else if s = "m" || s = "n" || s = "r" then 2 else 1

theorem rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower_instance :
    IntegralRetainedCutPoint rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion.offCutComplex[1]! integralSinhCoordinateEnv := by
  apply integral_retained_cut_point_of_near rfl (by analytic_power_expression)
  rotate_left 1
  · have h : ContinuousAt (fun z : ℂ => 1 + Complex.log (z ^ 2)) (-1) := by
      have hZ : ContinuousAt (fun z : ℂ => z ^ 2) (-1) := by fun_prop
      exact continuousAt_const.add ((continuousAt_clog (by norm_num [Complex.mem_slitPlane_iff])).comp hZ)
    have h' := h.eventually (Complex.isOpen_slitPlane.mem_nhds (show 1 + Complex.log ((-1 : ℂ) ^ 2) ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [integral_coordinate_sample_near (f := fun z => z ^ 2) (by fun_prop)
      (by norm_num [Complex.mem_slitPlane_iff]), h'] with z ⟨hz, hs⟩ hB
    integral_cut_point_values [rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower, rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion]
    norm_num [integralSinhCoordinateEnv, hz, Complex.cpow_natCast, intValue?_eq_some_iff]
    exact ⟨⟨Or.inr ⟨2, by norm_num⟩, Or.inr ⟨2, by norm_num⟩,
      Or.inl (by simpa [Complex.mem_slitPlane_iff] using hB)⟩, Or.inr ⟨2, by norm_num⟩⟩
  all_goals integral_cut_point_values [rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionIntegralXPower, rubi06_07_08Rule029XPowerTimesPowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion]
  all_goals norm_num [integralSinhCoordinateEnv, Complex.cpow_natCast, intValue?_eq_some_iff]
  · exact ⟨2, by norm_num⟩
  · exact ⟨⟨0, by norm_num⟩, ⟨4, by norm_num⟩⟩

end OSR.Rubi
