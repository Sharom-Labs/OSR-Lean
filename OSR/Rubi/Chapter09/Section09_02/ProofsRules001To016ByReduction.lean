module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_02.StatedRules001To020
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PiecewiseLinear
import OSR.Toolkit.PiecewiseLinearIntegrals
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 9.2: powers of two piecewise linear functions

`b u - a v` is constant on every interval for piecewise linear functions `u` and `v` with the derivatives `a`
and `b`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_02Rule002FunctionOverFunctionReduction_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Rule002FunctionOverFunctionReduction.conditions rubi09_02Rule002FunctionOverFunctionReduction.body rubi09_02Rule002FunctionOverFunctionReduction.result rubi09_02Rule002FunctionOverFunctionReduction.integrals := by
  refine L.reductionHolds_of_hasDerivAt_one_integral fun env hc t hF => ?_
  rw [rubi09_02Rule002FunctionOverFunctionReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  obtain ⟨d1, -⟩ := hu.self_of_nhds
  obtain ⟨d2, -⟩ := hv.self_of_nhds
  have u0 : I.ext.fn "u" [t] ≠ 0 := by have := hF.self_of_nhds; tauto
  refine ⟨fun y => b * y * a⁻¹, _, -1 * ((b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) * a⁻¹), ((hasDerivAt_id' t).const_mul b).mul_const _, ?_, ?_⟩
  · field_simp
    ring
  · filter_upwards [hF, hu, hv, PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)] with y hw hy hz hK 
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    simp only [e1, e2, hK]
    exact ⟨by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rubi09_02Rule002FunctionOverFunctionReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule002FunctionOverFunctionReduction.heads rubi09_02Rule002FunctionOverFunctionReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule002FunctionOverFunctionReduction.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rubi09_02Rule002FunctionOverFunctionReduction_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule002FunctionOverFunctionReduction.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule002FunctionOverFunctionReduction.heads]) _ rfl)⟩

theorem rubi09_02Rule002FunctionOverFunctionReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule002FunctionOverFunctionReduction.heads rubi09_02Rule002FunctionOverFunctionReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule002FunctionOverFunctionReduction.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rubi09_02Rule002FunctionOverFunctionReduction_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule002FunctionOverFunctionReduction.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule002FunctionOverFunctionReduction.heads]) _ rfl)⟩

theorem rubi09_02Rule003FunctionPowerOverFunctionReduction_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Rule003FunctionPowerOverFunctionReduction.conditions rubi09_02Rule003FunctionPowerOverFunctionReduction.body rubi09_02Rule003FunctionPowerOverFunctionReduction.result rubi09_02Rule003FunctionPowerOverFunctionReduction.integrals := by
  refine L.reductionHolds_of_hasDerivAt_one_integral fun env hc t hF => ?_
  rw [rubi09_02Rule003FunctionPowerOverFunctionReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [mul_eq_zero, not_or]
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hn : env "n" ≠ 0 := by
    have : ¬env "n" = 0 := by tauto
    exact fun h => this (by linear_combination h)
  obtain ⟨d1, -⟩ := hu.self_of_nhds
  obtain ⟨d2, -⟩ := hv.self_of_nhds
  have u0 : I.ext.fn "u" [t] ≠ 0 := by have := hF.self_of_nhds; tauto
  have pv : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "v" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv.self_of_nhds
  refine ⟨fun y => P.pow (I.ext.fn "v" [y]) (env "n") * (a * env "n")⁻¹, _, -1 * ((b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) * a⁻¹), (L.hasDerivAt_pow_comp d2 (.inr pv.self_of_nhds)).mul_const _, ?_, ?_⟩
  · have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    rw [e3, v4]
    field_simp
    ring
  · filter_upwards [hF, hu, hv, PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1), pv] with y hw hy hz hK qv
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    obtain ⟨v5, v6, v7, v8, v9⟩ := L.pow_shift qv
    have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    simp only [e1, e2, hK, e3]
    exact ⟨by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rubi09_02Rule003FunctionPowerOverFunctionReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule003FunctionPowerOverFunctionReduction.heads rubi09_02Rule003FunctionPowerOverFunctionReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule003FunctionPowerOverFunctionReduction.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rubi09_02Rule003FunctionPowerOverFunctionReduction_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule003FunctionPowerOverFunctionReduction.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule003FunctionPowerOverFunctionReduction.heads]) _ rfl)⟩

theorem rubi09_02Rule003FunctionPowerOverFunctionReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule003FunctionPowerOverFunctionReduction.heads rubi09_02Rule003FunctionPowerOverFunctionReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule003FunctionPowerOverFunctionReduction.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rubi09_02Rule003FunctionPowerOverFunctionReduction_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule003FunctionPowerOverFunctionReduction.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule003FunctionPowerOverFunctionReduction.heads]) _ rfl)⟩

theorem rubi09_02Rule004OneOverTwoFunctionsExpansion_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ApartHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Rule004OneOverTwoFunctionsExpansion.conditions rubi09_02Rule004OneOverTwoFunctionsExpansion.body rubi09_02Rule004OneOverTwoFunctionsExpansion.result rubi09_02Rule004OneOverTwoFunctionsExpansion.integrals := by
  refine L.reductionHolds_of_hasDerivAt_two_integrals fun env hc t hF => ?_
  rw [rubi09_02Rule004OneOverTwoFunctionsExpansion] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [mul_eq_zero, not_or] at hF ⊢
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ (by tauto) t (by simp only []; tauto) (by simp only []; tauto)
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have u0 : I.ext.fn "u" [t] ≠ 0 := by have := hF.self_of_nhds; tauto
  have v0 : I.ext.fn "v" [t] ≠ 0 := by have := hF.self_of_nhds; tauto
  refine ⟨fun y => 0, _, b * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹, -1 * (a * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹), hasDerivAt_const t 0, ?_, ?_⟩
  · obtain ⟨k, hk0⟩ : ∃ k, k = b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] := ⟨_, rfl⟩
    rw [← hk0] at hk ⊢
    field_simp
    linear_combination hk0
  · filter_upwards [hF, hu, hv, PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)] with y hw hy hz hK 
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    simp only [e1, e2, hK]
    exact ⟨by tauto, by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rubi09_02Rule004OneOverTwoFunctionsExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule004OneOverTwoFunctionsExpansion.heads rubi09_02Rule004OneOverTwoFunctionsExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule004OneOverTwoFunctionsExpansion.heads, Heads.derivative, Heads.piecewiseLinear, Heads.nowhereEqual], fun E hE =>
    rubi09_02Rule004OneOverTwoFunctionsExpansion_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule004OneOverTwoFunctionsExpansion.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule004OneOverTwoFunctionsExpansion.heads]) _ rfl)
      (apartHeadHasItsMeaning_real (by simp [rubi09_02Rule004OneOverTwoFunctionsExpansion.heads]) hE)⟩

theorem rubi09_02Rule004OneOverTwoFunctionsExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule004OneOverTwoFunctionsExpansion.heads rubi09_02Rule004OneOverTwoFunctionsExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule004OneOverTwoFunctionsExpansion.heads, Heads.derivative, Heads.piecewiseLinear, Heads.nowhereEqual], fun E hE =>
    rubi09_02Rule004OneOverTwoFunctionsExpansion_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule004OneOverTwoFunctionsExpansion.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule004OneOverTwoFunctionsExpansion.heads]) _ rfl)
      (apartHeadHasItsMeaning_complex (by simp [rubi09_02Rule004OneOverTwoFunctionsExpansion.heads]) hE)⟩

theorem rubi09_02Rule007FunctionPowerOverFunctionReduction_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ApartHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Rule007FunctionPowerOverFunctionReduction.conditions rubi09_02Rule007FunctionPowerOverFunctionReduction.body rubi09_02Rule007FunctionPowerOverFunctionReduction.result rubi09_02Rule007FunctionPowerOverFunctionReduction.integrals := by
  refine L.reductionHolds_of_hasDerivAt_one_integral fun env hc t hF => ?_
  rw [rubi09_02Rule007FunctionPowerOverFunctionReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [mul_eq_zero, not_or]
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hn : env "n" + 1 ≠ 0 := by
    have : ¬env "n" = -1 := by tauto
    exact fun h => this (by linear_combination h)
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ (by tauto) t (by simp only []; tauto) (by simp only []; tauto)
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have u0 : I.ext.fn "u" [t] ≠ 0 := by have := hF.self_of_nhds; tauto
  have pv : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "v" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv.self_of_nhds
  refine ⟨fun y => P.pow (I.ext.fn "v" [y]) (env "n" + 1) * ((env "n" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]))⁻¹, _, -1 * (a * (env "n" + 1) * ((env "n" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]))⁻¹), (L.hasDerivAt_pow_comp d2 (.inr v1)).mul_const _, ?_, ?_⟩
  · obtain ⟨k, hk0⟩ : ∃ k, k = b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] := ⟨_, rfl⟩
    rw [← hk0] at hk ⊢
    rw [show env "n" + 1 + -1 = env "n" by ring, v3]
    field_simp
    linear_combination P.pow (I.ext.fn "v" [t]) (env "n") * hk0
  · filter_upwards [hF, hu, hv, PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1), pv] with y hw hy hz hK qv
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    obtain ⟨v5, v6, v7, v8, v9⟩ := L.pow_shift qv
    simp only [e1, e2, hK]
    exact ⟨by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rubi09_02Rule007FunctionPowerOverFunctionReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule007FunctionPowerOverFunctionReduction.heads rubi09_02Rule007FunctionPowerOverFunctionReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule007FunctionPowerOverFunctionReduction.heads, Heads.derivative, Heads.piecewiseLinear, Heads.nowhereEqual], fun E hE =>
    rubi09_02Rule007FunctionPowerOverFunctionReduction_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule007FunctionPowerOverFunctionReduction.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule007FunctionPowerOverFunctionReduction.heads]) _ rfl)
      (apartHeadHasItsMeaning_real (by simp [rubi09_02Rule007FunctionPowerOverFunctionReduction.heads]) hE)⟩

theorem rubi09_02Rule007FunctionPowerOverFunctionReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule007FunctionPowerOverFunctionReduction.heads rubi09_02Rule007FunctionPowerOverFunctionReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule007FunctionPowerOverFunctionReduction.heads, Heads.derivative, Heads.piecewiseLinear, Heads.nowhereEqual], fun E hE =>
    rubi09_02Rule007FunctionPowerOverFunctionReduction_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule007FunctionPowerOverFunctionReduction.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule007FunctionPowerOverFunctionReduction.heads]) _ rfl)
      (apartHeadHasItsMeaning_complex (by simp [rubi09_02Rule007FunctionPowerOverFunctionReduction.heads]) hE)⟩

theorem rubi09_02Rule011TwoFunctionPowersClosedForm_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ApartHeadHasItsMeaning I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi09_02Rule011TwoFunctionPowersClosedForm.conditions rubi09_02Rule011TwoFunctionPowersClosedForm.body rubi09_02Rule011TwoFunctionPowersClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  rw [rubi09_02Rule011TwoFunctionPowersClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [mul_eq_zero, not_or]
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hn : env "m" + 1 ≠ 0 := by
    have : ¬env "m" = -1 := by tauto
    exact fun h => this (by linear_combination h)
  have hmn : env "m" + env "n" + 2 = 0 := by tauto
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ (by tauto) t (by simp only []; tauto) (by simp only []; tauto)
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have pu : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "u" [y]) (env "m") := hF.mono fun y hy => by tauto
  obtain ⟨u0, u1, u2, u3, u4⟩ := L.pow_shift pu.self_of_nhds
  have pv : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "v" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv.self_of_nhds
  refine ⟨fun y => -1 * (P.pow (I.ext.fn "u" [y]) (env "m" + 1) * P.pow (I.ext.fn "v" [y]) (env "n" + 1)) * ((env "m" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]))⁻¹, _, (((L.hasDerivAt_pow_comp d1 (.inr u1)).fun_mul (L.hasDerivAt_pow_comp d2 (.inr v1))).const_mul (-1)).mul_const _, ?_, ?_⟩
  · obtain ⟨k, hk0⟩ : ∃ k, k = b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] := ⟨_, rfl⟩
    rw [← hk0] at hk ⊢
    rw [show env "m" + 1 + -1 = env "m" by ring, show env "n" + 1 + -1 = env "n" by ring, u3, v3, show env "n" = -2 - env "m" by linear_combination hmn]
    field_simp
    linear_combination P.pow (I.ext.fn "u" [t]) (env "m") * P.pow (I.ext.fn "v" [t]) (-2 - env "m") * (env "m" + 1) * hk0
  · filter_upwards [hF, hu, hv, PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1), pu, pv] with y hw hy hz hK qu qv
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    obtain ⟨u5, u6, u7, u8, u9⟩ := L.pow_shift qu
    obtain ⟨v5, v6, v7, v8, v9⟩ := L.pow_shift qv
    simp only [e1, e2, hK]
    exact ⟨by tauto, by ring⟩

theorem rubi09_02Rule011TwoFunctionPowersClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule011TwoFunctionPowersClosedForm.heads rubi09_02Rule011TwoFunctionPowersClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule011TwoFunctionPowersClosedForm.heads, Heads.derivative, Heads.piecewiseLinear, Heads.nowhereEqual], fun E hE =>
    rubi09_02Rule011TwoFunctionPowersClosedForm_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule011TwoFunctionPowersClosedForm.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule011TwoFunctionPowersClosedForm.heads]) _ rfl)
      (apartHeadHasItsMeaning_real (by simp [rubi09_02Rule011TwoFunctionPowersClosedForm.heads]) hE)⟩

theorem rubi09_02Rule011TwoFunctionPowersClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule011TwoFunctionPowersClosedForm.heads rubi09_02Rule011TwoFunctionPowersClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule011TwoFunctionPowersClosedForm.heads, Heads.derivative, Heads.piecewiseLinear, Heads.nowhereEqual], fun E hE =>
    rubi09_02Rule011TwoFunctionPowersClosedForm_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule011TwoFunctionPowersClosedForm.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule011TwoFunctionPowersClosedForm.heads]) _ rfl)
      (apartHeadHasItsMeaning_complex (by simp [rubi09_02Rule011TwoFunctionPowersClosedForm.heads]) hE)⟩

theorem rubi09_02Rule015TwoFunctionPowersReduction_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ApartHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Rule015TwoFunctionPowersReduction.conditions rubi09_02Rule015TwoFunctionPowersReduction.body rubi09_02Rule015TwoFunctionPowersReduction.result rubi09_02Rule015TwoFunctionPowersReduction.integrals := by
  refine L.reductionHolds_of_hasDerivAt_one_integral fun env hc t hF => ?_
  rw [rubi09_02Rule015TwoFunctionPowersReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [mul_eq_zero, not_or]
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hn : env "m" + 1 ≠ 0 := by
    have : ¬env "m" = -1 := by tauto
    exact fun h => this (by linear_combination h)
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ (by tauto) t (by simp only []; tauto) (by simp only []; tauto)
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have pu : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "u" [y]) (env "m") := hF.mono fun y hy => by tauto
  obtain ⟨u0, u1, u2, u3, u4⟩ := L.pow_shift pu.self_of_nhds
  have pv : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "v" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv.self_of_nhds
  refine ⟨fun y => -1 * (P.pow (I.ext.fn "u" [y]) (env "m" + 1) * P.pow (I.ext.fn "v" [y]) (env "n" + 1)) * ((env "m" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]))⁻¹, _, b * (env "m" + env "n" + 2) * ((env "m" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]))⁻¹, (((L.hasDerivAt_pow_comp d1 (.inr u1)).fun_mul (L.hasDerivAt_pow_comp d2 (.inr v1))).const_mul (-1)).mul_const _, ?_, ?_⟩
  · obtain ⟨k, hk0⟩ : ∃ k, k = b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] := ⟨_, rfl⟩
    rw [← hk0] at hk ⊢
    rw [show env "m" + 1 + -1 = env "m" by ring, show env "n" + 1 + -1 = env "n" by ring, u3, v3]
    field_simp
    linear_combination P.pow (I.ext.fn "u" [t]) (env "m") * P.pow (I.ext.fn "v" [t]) (env "n") * (env "m" + 1) * hk0
  · filter_upwards [hF, hu, hv, PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1), pu, pv] with y hw hy hz hK qu qv
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    obtain ⟨u5, u6, u7, u8, u9⟩ := L.pow_shift qu
    obtain ⟨v5, v6, v7, v8, v9⟩ := L.pow_shift qv
    simp only [e1, e2, hK]
    exact ⟨by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rubi09_02Rule015TwoFunctionPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule015TwoFunctionPowersReduction.heads rubi09_02Rule015TwoFunctionPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule015TwoFunctionPowersReduction.heads, Heads.derivative, Heads.piecewiseLinear, Heads.nowhereEqual], fun E hE =>
    rubi09_02Rule015TwoFunctionPowersReduction_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule015TwoFunctionPowersReduction.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule015TwoFunctionPowersReduction.heads]) _ rfl)
      (apartHeadHasItsMeaning_real (by simp [rubi09_02Rule015TwoFunctionPowersReduction.heads]) hE)⟩

theorem rubi09_02Rule015TwoFunctionPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule015TwoFunctionPowersReduction.heads rubi09_02Rule015TwoFunctionPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule015TwoFunctionPowersReduction.heads, Heads.derivative, Heads.piecewiseLinear, Heads.nowhereEqual], fun E hE =>
    rubi09_02Rule015TwoFunctionPowersReduction_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule015TwoFunctionPowersReduction.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule015TwoFunctionPowersReduction.heads]) _ rfl)
      (apartHeadHasItsMeaning_complex (by simp [rubi09_02Rule015TwoFunctionPowersReduction.heads]) hE)⟩

theorem rubi09_02Rule016TwoFunctionPowersReduction_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ApartHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Rule016TwoFunctionPowersReduction.conditions rubi09_02Rule016TwoFunctionPowersReduction.body rubi09_02Rule016TwoFunctionPowersReduction.result rubi09_02Rule016TwoFunctionPowersReduction.integrals := by
  refine L.reductionHolds_of_hasDerivAt_one_integral fun env hc t hF => ?_
  rw [rubi09_02Rule016TwoFunctionPowersReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [mul_eq_zero, not_or]
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hn : env "m" + 1 ≠ 0 := by
    have : ¬env "m" = -1 := by tauto
    exact fun h => this (by linear_combination h)
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ (by tauto) t (by simp only []; tauto) (by simp only []; tauto)
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have pu : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "u" [y]) (env "m") := hF.mono fun y hy => by tauto
  obtain ⟨u0, u1, u2, u3, u4⟩ := L.pow_shift pu.self_of_nhds
  have pv : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "v" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv.self_of_nhds
  refine ⟨fun y => -1 * (P.pow (I.ext.fn "u" [y]) (env "m" + 1) * P.pow (I.ext.fn "v" [y]) (env "n" + 1)) * ((env "m" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]))⁻¹, _, b * (env "m" + env "n" + 2) * ((env "m" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]))⁻¹, (((L.hasDerivAt_pow_comp d1 (.inr u1)).fun_mul (L.hasDerivAt_pow_comp d2 (.inr v1))).const_mul (-1)).mul_const _, ?_, ?_⟩
  · obtain ⟨k, hk0⟩ : ∃ k, k = b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] := ⟨_, rfl⟩
    rw [← hk0] at hk ⊢
    rw [show env "m" + 1 + -1 = env "m" by ring, show env "n" + 1 + -1 = env "n" by ring, u3, v3]
    field_simp
    linear_combination P.pow (I.ext.fn "u" [t]) (env "m") * P.pow (I.ext.fn "v" [t]) (env "n") * (env "m" + 1) * hk0
  · filter_upwards [hF, hu, hv, PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1), pu, pv] with y hw hy hz hK qu qv
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    obtain ⟨u5, u6, u7, u8, u9⟩ := L.pow_shift qu
    obtain ⟨v5, v6, v7, v8, v9⟩ := L.pow_shift qv
    simp only [e1, e2, hK]
    exact ⟨by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rubi09_02Rule016TwoFunctionPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule016TwoFunctionPowersReduction.heads rubi09_02Rule016TwoFunctionPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule016TwoFunctionPowersReduction.heads, Heads.derivative, Heads.piecewiseLinear, Heads.nowhereEqual], fun E hE =>
    rubi09_02Rule016TwoFunctionPowersReduction_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule016TwoFunctionPowersReduction.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule016TwoFunctionPowersReduction.heads]) _ rfl)
      (apartHeadHasItsMeaning_real (by simp [rubi09_02Rule016TwoFunctionPowersReduction.heads]) hE)⟩

theorem rubi09_02Rule016TwoFunctionPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule016TwoFunctionPowersReduction.heads rubi09_02Rule016TwoFunctionPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule016TwoFunctionPowersReduction.heads, Heads.derivative, Heads.piecewiseLinear, Heads.nowhereEqual], fun E hE =>
    rubi09_02Rule016TwoFunctionPowersReduction_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule016TwoFunctionPowersReduction.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule016TwoFunctionPowersReduction.heads]) _ rfl)
      (apartHeadHasItsMeaning_complex (by simp [rubi09_02Rule016TwoFunctionPowersReduction.heads]) hE)⟩

theorem rubi09_02Rule014TwoFunctionPowersReduction_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Rule014TwoFunctionPowersReduction.conditions rubi09_02Rule014TwoFunctionPowersReduction.body rubi09_02Rule014TwoFunctionPowersReduction.result rubi09_02Rule014TwoFunctionPowersReduction.integrals := by
  refine L.reductionHolds_of_hasDerivAt_one_integral fun env hc t hF => ?_
  rw [rubi09_02Rule014TwoFunctionPowersReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [mul_eq_zero, not_or]
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd (by tauto)
  replace hv := hv t (hF.mono fun y hy => by tauto)
  have hn : env "m" + env "n" + 1 ≠ 0 := by
    have : ¬env "m" + env "n" + 1 = 0 := by tauto
    exact fun h => this (by linear_combination h)
  obtain ⟨d1, -⟩ := hu.self_of_nhds
  obtain ⟨d2, -⟩ := hv.self_of_nhds
  have pu : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "u" [y]) (env "m") := hF.mono fun y hy => by tauto
  obtain ⟨u0, u1, u2, u3, u4⟩ := L.pow_shift pu.self_of_nhds
  have pv : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "v" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv.self_of_nhds
  refine ⟨fun y => P.pow (I.ext.fn "u" [y]) (env "m" + 1) * P.pow (I.ext.fn "v" [y]) (env "n") * (a * (env "m" + env "n" + 1))⁻¹, _, -1 * (env "n" * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) * (a * (env "m" + env "n" + 1))⁻¹), ((L.hasDerivAt_pow_comp d1 (.inr u1)).fun_mul (L.hasDerivAt_pow_comp d2 (.inr pv.self_of_nhds))).mul_const _, ?_, ?_⟩
  · have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    rw [e3, show env "m" + 1 + -1 = env "m" by ring, u3, v4]
    field_simp
    ring
  · filter_upwards [hF, hu, hv, PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1), pu, pv] with y hw hy hz hK qu qv
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨-, e2, g2⟩ := hz
    obtain ⟨u5, u6, u7, u8, u9⟩ := L.pow_shift qu
    obtain ⟨v5, v6, v7, v8, v9⟩ := L.pow_shift qv
    have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    simp only [e1, e2, hK, e3]
    exact ⟨by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rubi09_02Rule014TwoFunctionPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule014TwoFunctionPowersReduction.heads rubi09_02Rule014TwoFunctionPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule014TwoFunctionPowersReduction.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rubi09_02Rule014TwoFunctionPowersReduction_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule014TwoFunctionPowersReduction.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule014TwoFunctionPowersReduction.heads]) _ rfl)⟩

theorem rubi09_02Rule014TwoFunctionPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule014TwoFunctionPowersReduction.heads rubi09_02Rule014TwoFunctionPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule014TwoFunctionPowersReduction.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rubi09_02Rule014TwoFunctionPowersReduction_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule014TwoFunctionPowersReduction.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule014TwoFunctionPowersReduction.heads]) _ rfl)⟩

theorem rubi09_02Rule001FunctionPowerSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_02Rule001FunctionPowerSubstitution.conditions rubi09_02Rule001FunctionPowerSubstitution.body rubi09_02Rule001FunctionPowerSubstitution.result rubi09_02Rule001FunctionPowerSubstitution.integrals rubi09_02Rule001FunctionPowerSubstitution.substs := by
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  rw [rubi09_02Rule001FunctionPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  refine ⟨fun y => I.ext.fn "u" [y], a, a⁻¹, hu.self_of_nhds.1, hF.mono fun y hy => hy.1, fun y => rfl,
    (L.pow.defined_nhds _ _ hF.self_of_nhds.2).mono fun w hw => hw, ?_, hu.mono fun y hy Φ => ?_⟩
  · field_simp
  · obtain ⟨-, e1, g1⟩ := hy
    simp only [e1]
    exact ⟨by tauto, by ring⟩

theorem rubi09_02Rule001FunctionPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule001FunctionPowerSubstitution.heads rubi09_02Rule001FunctionPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule001FunctionPowerSubstitution.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rubi09_02Rule001FunctionPowerSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule001FunctionPowerSubstitution.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule001FunctionPowerSubstitution.heads]) _ rfl)⟩

theorem rubi09_02Rule001FunctionPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule001FunctionPowerSubstitution.heads rubi09_02Rule001FunctionPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule001FunctionPowerSubstitution.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rubi09_02Rule001FunctionPowerSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule001FunctionPowerSubstitution.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule001FunctionPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi
