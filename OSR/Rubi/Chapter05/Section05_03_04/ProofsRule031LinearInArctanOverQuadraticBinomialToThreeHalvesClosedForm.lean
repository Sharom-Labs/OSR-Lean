module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules013To033WithPowersOfQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: `(a + b arctan(c x))/(d + e x²)^(3/2)` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm.conditions rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm.body rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he, c0⟩ := hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  subst he
  have e3 : (3 : 𝕜) * 2⁻¹ = 1 + 2⁻¹ := by norm_num
  have key : ∀ᶠ v in 𝓝 t, I.arctanDefined (c * v) ∧ SquareRootDefinedAndNonzero I (d + c ^ 2 * d * v ^ 2) ∧ d ≠ 0 := by
    refine hF.mono fun v hv => ?_
    have h1 : P.powDefined (d + c ^ 2 * d * v ^ 2) (3 * 2⁻¹) := hv.2.1.resolve_left fun ⟨n, hn, _⟩ => by
      have h0 : ((3 : ℤ) : 𝕜) = ((2 * n : ℤ) : 𝕜) := by
        push_cast
        rw [← hn]
        field_simp
      have := Int.cast_injective h0
      omega
    have h2 := L.pow.ne_zero _ _ h1
    exact ⟨hv.1, ⟨L.root_of_half _ _ 2 h1 (by push_cast; norm_num), h2⟩, fun h => h2 (by rw [h]; ring)⟩
  obtain ⟨hA, ⟨hr, U0⟩, d0⟩ := key.self_of_nhds
  have r0 := L.root_ne_zero hr U0
  have r2 := L.root_sq _ hr
  have q0 := A.ne _ hA
  have hw : HasDerivAt (fun v => c * v) c t := by simpa using (hasDerivAt_id' t).const_mul c
  have hy := (((A.arctan _ hA).comp t hw).const_mul b).const_add a
  have hU : HasDerivAt (fun v => d + c ^ 2 * d * v ^ 2) (c ^ 2 * d * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (c ^ 2 * d)).const_add d
  have hR := (HasLogarithmicDerivativeAt.of_deriv hU U0).root L hr
  have h1 := (hR.2.const_mul (c * d)).fun_inv (mul_ne_zero (mul_ne_zero c0 d0) r0)
  have h2 := (hR.2.const_mul d).fun_inv (mul_ne_zero d0 r0)
  have h3 := (h1.const_mul b).fun_add (((hasDerivAt_id' t).fun_mul hy).fun_mul h2)
  have eP : P.pow (d + c ^ 2 * d * t ^ 2) (3 * 2⁻¹) = I.root (d + c ^ 2 * d * t ^ 2) 2 ^ 3 := by
    have h4 := (L.pow_int_half (m := 3 * 2⁻¹) (j := 1) (by push_cast; norm_num) ⟨hr, U0⟩).2.2
    rw [h4, zpow_one]
    linear_combination -(I.root (d + c ^ 2 * d * t ^ 2) 2) * r2
  refine ⟨_, _, h3, ?_, key.mono fun v hv => ⟨?_, rfl⟩⟩
  · rw [eP]
    simp only [Function.comp_apply]
    have e4 : d + c ^ 2 * d * t ^ 2 = d * (1 + (c * t) ^ 2) := by ring
    generalize I.arctan (c * t) = y at *
    generalize hs : I.root (d + c ^ 2 * d * t ^ 2) 2 = s at *
    rw [e4] at r2 ⊢
    have e5 : (1 + (c * t) ^ 2) = s ^ 2 * d⁻¹ := by
      rw [r2]
      field_simp
    have e6 : (c * t) ^ 2 = s ^ 2 * d⁻¹ - 1 := by linear_combination e5
    rw [e5]
    field_simp
    have e7 : s ^ 2 = d * (1 + (c * t) ^ 2) := r2
    linear_combination -(a + b * y) * e7
  · obtain ⟨k1, ⟨k2, k3⟩, k4⟩ := hv
    have k5 := L.root_ne_zero k2 k3
    have k6 := mul_ne_zero (mul_ne_zero c0 k4) k5
    have k7 := mul_ne_zero k4 k5
    tauto

theorem rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm.heads])
    (fun E _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E _ => rubi05_03_04Rule031LinearInArctanOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
