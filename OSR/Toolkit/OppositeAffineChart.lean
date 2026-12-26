module

public import OSR.Toolkit.LinearFactorsOfQuadratic
public import OSR.Toolkit.LocallyConstantBases

@[expose] public section

/-! Proof of the opposite chart for a single scaled affine factor. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

-- The two powers have the same logarithmic derivative: the variable factor
-- of both bases is the same affine function, and the scale is constant.
macro "opposite_affine_chart" r:ident heads:ident a:term:max b:term:max q:term:max scale:term : tactic => `(tactic| (
  refine holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, $heads:ident]) ?_ (.inl rfl) ?_
  · intro E
    refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    have he' : e = ($r:ident).offCutComplex.head! := by simpa [$r:ident] using he
    subst e
    slope_values [$r:ident] at hc
    refine ⟨hF.mono fun z hz => ?_, ?_⟩
    · simp only [$r:ident, List.head!]
      slope_values [$r:ident]
      grind
    · have hSlope : env ($b) ≠ 0 := by tauto
      have hScale : ($scale : (String → ℂ) → ℂ) env ≠ 0 := by dsimp; grind
      refine ((hasNonzeroDerivativeNear_affine_of_slope_ne_zero (A := ($a : (String → ℂ) → ℂ) env) hSlope).const_mul
        hScale).congr fun z => ?_
      simp only [$r:ident, List.head!]
      slope_values [$r:ident]
      ring
  · intro E
    have L := InterpretationLaws.complexWithHeads E
    have hB := restrictedIntegrandHasValueAndPowers_complex E ($r:ident).conditions ($r:ident).body
      ($r:ident).offCutComplex [] [(($r:ident).offCutComplex.head!, .var ($q))] (by simp [$r:ident])
    refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
    have hF := hN.self_of_nhds
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, $r:ident, List.head!] at hz
    slope_values [$r:ident] at hc hF hz ⊢
    have hU : (PowerExtension.complexWithHeads E).powDefined (($a : (String → ℂ) → ℂ) env + env ($b) * x) (env ($q)) := by first | exact hF.1.2 | exact hF.2 | simpa only [zero_add] using hF.1
    have hU0 := L.pow.ne_zero _ _ hU
    refine ⟨by grind, by grind, by ring, ?_⟩
    have hNew := L.pow_ne hz
    generalize (PowerExtension.complexWithHeads E).pow _ (env ($q)) = y at hNew ⊢
    field_simp))

end OSR.Toolkit
