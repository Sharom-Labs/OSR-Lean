module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_02.StatedRules001To020
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReadsDerivative
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.PiecewiseLinear
import OSR.Toolkit.PiecewiseLinearIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 9.2: `ln(a + b x)` and a power of a piecewise linear function -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction_holds_of_laws (L : InterpretationLaws I P) (G : LogDerivativeLaws I) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction.conditions rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction.body rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction.result rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction.integrals := by
  refine L.reductionHolds_of_hasDerivAt_two_integrals fun env hc t hF => ?_
  rw [rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨d1, -⟩ := hu.self_of_nhds
  have hb : env "b" ≠ 0 := by tauto
  have pu : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "u" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨u0, u1, u2, u3, u4⟩ := L.pow_shift pu.self_of_nhds
  have hl : I.lnDefined (env "a" + env "b" * t) := by have := hF.self_of_nhds; tauto
  have l0 := G.ln_ne _ hl
  have dl : HasDerivAt (fun y => env "a" + env "b" * y) (env "b" * 1) t :=
    ((hasDerivAt_id' t).const_mul _).const_add _
  refine ⟨fun y => P.pow (I.ext.fn "u" [y]) (env "n") * (env "a" + env "b" * y) * I.ln (env "a" + env "b" * y) * (env "b")⁻¹, _, -1,
    -1 * (a * env "n" * (env "b")⁻¹), (((L.hasDerivAt_pow_comp d1 (.inr pu.self_of_nhds)).fun_mul dl).fun_mul
      ((G.ln _ hl).comp t dl)).mul_const _, ?_, ?_⟩
  · have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    rw [e3, u4]
    simp only [Function.comp_apply]
    field_simp
    ring
  · filter_upwards [hF, hu, pu] with y hw hy qu
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨u5, u6, u7, u8, u9⟩ := L.pow_shift qu
    have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    simp only [e1, e3]
    exact ⟨by tauto, by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction.heads rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction.heads]) _ rfl)⟩

theorem rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction.heads rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction.heads, Heads.derivative, Heads.piecewiseLinear])
    (fun E hE => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (by decide) fun env hc t hw e he => by
      have hb : env "b" ≠ 0 := by
        have := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
        rw [rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction] at this
        read_rule at this
        tauto
      obtain rfl := List.mem_singleton.1 he
      refine (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add (env "a")).congr fun v => ?_
      rw [((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      simp [rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction])
    fun E hE => rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction.heads]) hE).complex_away_from_log_cut
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule018FunctionPowerTimesLogOfLinearReduction.heads]) _ rfl)

theorem rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction_holds_of_laws (L : InterpretationLaws I P) (G : LogDerivativeLaws I) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction.conditions rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction.body rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction.result rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction.integrals := by
  refine L.reductionHolds_of_hasDerivAt_two_integrals fun env hc t hF => ?_
  rw [rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd (by tauto)
  replace hu := hu t (hF.mono fun y hy => by tauto)
  obtain ⟨d1, -⟩ := hu.self_of_nhds
  have hb : env "b" ≠ 0 := by tauto
  have pu : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.fn "u" [y]) (env "n") := hF.mono fun y hy => by tauto
  obtain ⟨u0, u1, u2, u3, u4⟩ := L.pow_shift pu.self_of_nhds
  have hl : I.lnDefined (env "a" + env "b" * t) := by have := hF.self_of_nhds; tauto
  have l0 := G.ln_ne _ hl
  have dl : HasDerivAt (fun y => env "a" + env "b" * y) (env "b" * 1) t :=
    ((hasDerivAt_id' t).const_mul _).const_add _
  have hm : env "m" + 1 ≠ 0 := by
    have : ¬env "m" = -1 := by tauto
    exact fun h => this (by linear_combination h)
  have hd : env "b" * (env "m" + 1) ≠ 0 := mul_ne_zero hb hm
  have pv : ∀ᶠ y in 𝓝 t, P.powDefined (env "a" + env "b" * y) (env "m") := hF.mono fun y hy => by tauto
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv.self_of_nhds
  refine ⟨fun y => P.pow (I.ext.fn "u" [y]) (env "n") * P.pow (env "a" + env "b" * y) (env "m" + 1) * I.ln (env "a" + env "b" * y) * (env "b" * (env "m" + 1))⁻¹, _,
    -1 * (env "m" + 1)⁻¹, -1 * (a * env "n" * (env "b" * (env "m" + 1))⁻¹),
    (((L.hasDerivAt_pow_comp d1 (.inr pu.self_of_nhds)).fun_mul (L.hasDerivAt_pow_comp dl (.inr v1))).fun_mul
      ((G.ln _ hl).comp t dl)).mul_const _, ?_, ?_⟩
  · have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    rw [e3, u4, show env "m" + 1 + -1 = env "m" by ring, v3]
    simp only [Function.comp_apply]
    field_simp
    ring
  · filter_upwards [hF, hu, pu, pv] with y hw hy qu qv
    obtain ⟨-, e1, g1⟩ := hy
    obtain ⟨u5, u6, u7, u8, u9⟩ := L.pow_shift qu
    obtain ⟨v5, v6, v7, v8, v9⟩ := L.pow_shift qv
    have e3 : env "n" + -1 * 1 = env "n" + -1 := by ring
    simp only [e1, e3]
    exact ⟨by tauto, by tauto, fun Φ => ⟨by tauto, by ring⟩⟩

theorem rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction.heads rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction.heads, Heads.derivative, Heads.piecewiseLinear], fun E hE =>
    rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction.heads]) _ rfl)⟩

theorem rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction.heads rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction.heads, Heads.derivative, Heads.piecewiseLinear])
    (fun E hE => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (by decide) fun env hc t hw e he => by
      have hb : env "b" ≠ 0 := by
        have := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
        rw [rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction] at this
        read_rule at this
        tauto
      obtain rfl := List.mem_singleton.1 he
      refine (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add (env "a")).congr fun v => ?_
      rw [((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      simp [rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction])
    fun E hE => rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction.heads]) hE).complex_away_from_log_cut
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule020FunctionPowerTimesLinearPowerTimesLogOfLinearReduction.heads]) _ rfl)

end

end OSR.Rubi
