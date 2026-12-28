module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.StatedOffCutFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReciprocalPowerAcrossCut
import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Reciprocal trigonometric powers on the source domain -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem reciprocal_secant_binomial_power_factor {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P)
    (free : ∀ {u p q : 𝕜}, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → P.powDefined u q)
    {u v p K : 𝕜} (hv : v = u⁻¹) (hu : P.powDefined u p)
    (h : (∃ k : ℤ, K = k) ∨ ¬ ∃ k : ℤ, p = k) :
    let e := p + -1 * K
    v ≠ 0 ∧ P.powDefined u e ∧ P.powDefined v e ∧ P.powDefined v p ∧ P.powDefined v (-p) ∧
      P.pow v p ≠ 0 ∧ (P.pow v p)⁻¹ = P.pow u p ∧ P.pow v (-p) = P.pow u p ∧
      P.pow u e * P.pow v e = 1 := by
  rcases h with h | h
  · exact L.reciprocal_power_factor J hv hu h
  subst v
  dsimp only
  have de : P.powDefined u (p + -1 * K) := free hu h
  obtain ⟨df, ef⟩ := L.pow_reciprocal J de
  obtain ⟨dp, ep⟩ := L.pow_reciprocal J hu
  obtain ⟨dn, en⟩ := J.inv _ _ hu
  exact ⟨inv_ne_zero (L.pow.ne_zero _ _ hu), de, df, dp, dn, L.pow_ne dp,
    by rw [ep, inv_inv], en, by rw [ef, mul_inv_cancel₀ (L.pow_ne de)]⟩

/-- The reciprocal powers use the same branch whenever the source order is nonintegral. -/
def rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders : CalculusRule :=
  { rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:10"
    offCutComplex := []
    conditions := [.defined (.fn "k" (.args [(.var "m")])),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.nint (.var "m"))] }

noncomputable def rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
private theorem rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P)
    (free : ∀ {u p q : 𝕜}, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → P.powDefined u q) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.conditions
      rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.body rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.result rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.integrals := by
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  have hdk := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2
    hc.1
  have ho := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2
    hc.2.1
  have hdK : I.ext.fnDefined "k" [env "m"] := hdk.2
  have hk : (∃ k : ℤ, I.ext.fn "k" [env "m"] = k) ∨ ¬ ∃ k : ℤ, env "m" = k := by
    rcases ho with hi | hn
    · exact .inl (hi.2.imp fun k h => (I.toInt?_eq _ _).1 h)
    · exact .inr fun ⟨k, h⟩ => hn.2 ⟨k, (I.toInt?_eq _ _).2 h⟩
  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders] at hF
    slope_values [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.fn .sec (z) * (env "d")⁻¹ = (env "d" * I.cos (z))⁻¹ := by
      rw [L.fn.sec_eq, mul_inv_rev]
    have hd : P.powDefined (env "d" * I.cos (z)) (env "m") := hF.1
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := reciprocal_secant_binomial_power_factor L J free hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders]
  slope_values [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts]
  obtain ⟨hF, hc0, hv0, du, dv, dp, dn, h0, hpval, hnval, hfac⟩ := near.self_of_nhds
  have hcos : I.cos (env "e" + env "f" * t) ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1)
  have hdom := L.fn.sec_of _ hcos
  simp only [neg_one_mul] at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (1 : 𝕜)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h)
  · rw [hfac, one_mul]
    rw [hnval]

theorem rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_real :
    rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.HoldsForAllExponentsWithHeads rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads .real := by
  refine ⟨by simp [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_of_laws (InterpretationLaws.realWithHeads E)
    (PowerIdentities.realWithHeads E) (fun h hn => .inl (h.resolve_right fun z => hn z.2))

theorem rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_complex :
    rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.HoldsForAllExponentsWithHeads rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_of_laws (InterpretationLaws.complexWithHeads E)
    (PowerIdentities.complexWithHeads E) (fun h hn => .inl (h.resolve_right fun z => hn z.2))

/-- The reciprocal powers use the same branch whenever the source order is nonintegral. -/
def rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders : CalculusRule :=
  { rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:14"
    offCutComplex := []
    conditions := [.defined (.fn "k" (.args [(.var "m")])),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.nint (.var "m"))] }

noncomputable def rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
private theorem rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P)
    (free : ∀ {u p q : 𝕜}, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → P.powDefined u q) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.conditions
      rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.body rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.result rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.integrals := by
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  have hdk := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2
    hc.1
  have ho := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2
    hc.2.1
  have hdK : I.ext.fnDefined "k" [env "m"] := hdk.2
  have hk : (∃ k : ℤ, I.ext.fn "k" [env "m"] = k) ∨ ¬ ∃ k : ℤ, env "m" = k := by
    rcases ho with hi | hn
    · exact .inl (hi.2.imp fun k h => (I.toInt?_eq _ _).1 h)
    · exact .inr fun ⟨k, h⟩ => hn.2 ⟨k, (I.toInt?_eq _ _).2 h⟩
  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders] at hF
    slope_values [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.tan (z) * (env "d")⁻¹ = (env "d" * I.fn .cot (z))⁻¹ := by
      rw [L.fn.tan_eq, L.fn.cot_eq, mul_inv_rev, mul_inv_rev, inv_inv]
    have hd : P.powDefined (env "d" * I.fn .cot (z)) (env "m") := hF.1.2
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := reciprocal_secant_binomial_power_factor L J free hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders]
  slope_values [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts]
  obtain ⟨hF, hc0, hv0, du, dv, dp, dn, h0, hpval, hnval, hfac⟩ := near.self_of_nhds
  have hcos : I.cos (env "e" + env "f" * t) ≠ 0 := by
    intro he
    have hn := right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1.2)
    exact hn (by rw [L.fn.cot_eq, he, zero_mul])
  have hdom := L.fn.tan_of _ hcos
  simp only [neg_one_mul] at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (1 : 𝕜)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h)
  · rw [hfac, one_mul]
    rw [hnval]

theorem rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_real :
    rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.HoldsForAllExponentsWithHeads rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads .real := by
  refine ⟨by simp [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_of_laws (InterpretationLaws.realWithHeads E)
    (PowerIdentities.realWithHeads E) (fun h hn => .inl (h.resolve_right fun z => hn z.2))

theorem rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_complex :
    rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.HoldsForAllExponentsWithHeads rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_of_laws (InterpretationLaws.complexWithHeads E)
    (PowerIdentities.complexWithHeads E) (fun h hn => .inl (h.resolve_right fun z => hn z.2))

/-- The reciprocal powers use the same branch whenever the source order is nonintegral. -/
def rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders : CalculusRule :=
  { rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:17"
    offCutComplex := []
    conditions := [.defined (.fn "k" (.args [(.var "m")])),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.nint (.var "m"))] }

noncomputable def rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
private theorem rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P)
    (free : ∀ {u p q : 𝕜}, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → P.powDefined u q) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.conditions
      rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.body rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.result rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.integrals := by
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  have hdk := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2
    hc.1
  have ho := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2
    hc.2.1
  have hdK : I.ext.fnDefined "k" [env "m"] := hdk.2
  have hk : (∃ k : ℤ, I.ext.fn "k" [env "m"] = k) ∨ ¬ ∃ k : ℤ, env "m" = k := by
    rcases ho with hi | hn
    · exact .inl (hi.2.imp fun k h => (I.toInt?_eq _ _).1 h)
    · exact .inr fun ⟨k, h⟩ => hn.2 ⟨k, (I.toInt?_eq _ _).2 h⟩
  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders] at hF
    slope_values [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.sin (z) * (env "d")⁻¹ = (env "d" * I.fn .csc (z))⁻¹ := by
      rw [L.fn.csc_eq, mul_inv_rev, inv_inv]
    have hd : P.powDefined (env "d" * I.fn .csc (z)) (env "m") := hF.1.2
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have key := reciprocal_secant_binomial_power_factor L J free hv hd hk
    dsimp only at key
    exact And.intro hF (And.intro hc0 key)
  simp only [AllIntegrandsDefined, and_true]
  slope_values [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders]
  slope_values [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts]
  obtain ⟨hF, hc0, hv0, du, dv, dp, dn, h0, hpval, hnval, hfac⟩ := near.self_of_nhds
  simp only [neg_one_mul] at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (1 : 𝕜)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h)
  · rw [hfac, one_mul]
    rw [hnval]

theorem rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_real :
    rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.HoldsForAllExponentsWithHeads rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads .real := by
  refine ⟨by simp [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_of_laws (InterpretationLaws.realWithHeads E)
    (PowerIdentities.realWithHeads E) (fun h hn => .inl (h.resolve_right fun z => hn z.2))

theorem rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_complex :
    rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.HoldsForAllExponentsWithHeads rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_holds_of_laws (InterpretationLaws.complexWithHeads E)
    (PowerIdentities.complexWithHeads E) (fun h hn => .inl (h.resolve_right fun z => hn z.2))

private theorem half_not_int : ¬ ∃ j : ℤ, (1 / 2 : ℂ) = j := by
  rintro ⟨j, h⟩
  have hr : (1 / 2 : ℝ) = j := by simpa using congrArg Complex.re h
  have h₀ : (0 : ℤ) < j := by exact_mod_cast (show (0 : ℝ) < j by linarith)
  have h₁ : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
  omega

private theorem half_not_int_real : ¬ ∃ j : ℤ, (1 / 2 : ℝ) = j := by
  rintro ⟨j, h⟩
  apply half_not_int
  exact ⟨j, by simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_intCast] using congrArg Complex.ofReal h⟩

theorem rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_instance_real :
    let r := rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "m" then 1 / 2 else if s = "x" ∨ s = "b" then 0 else 1
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have hs : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, div_self hs.ne']
  norm_num [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders, rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, not_exists.mp half_not_int_real, RealFunctions.csc, RealFunctions.sec, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, hcot, hs, hs.ne']

theorem rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_instance_complex :
    let r := rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders
    let env : String → ℂ := fun s => if s = "e" then (Real.pi : ℂ) / 4 else if s = "m" then 1 / 2 else if s = "x" ∨ s = "b" then 0 else 1
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have hs : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hsC : (↑(Real.sqrt 2) / 2 : ℂ) ∈ Complex.slitPlane := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.ofReal_mem_slitPlane.2 hs
  have hiC : ((↑(Real.sqrt 2) / 2 : ℂ)⁻¹) ∈ Complex.slitPlane := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_ofNat] using
      Complex.ofReal_mem_slitPlane.2 (inv_pos.mpr hs)
  have hsneC := Complex.slitPlane_ne_zero hsC
  have hcot : Complex.cot ((Real.pi : ℂ) / 4) = 1 := by
    rw [Complex.cot, reciprocal_sample_sin, reciprocal_sample_cos]
    apply div_self
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.ofReal_ne_zero.mpr hs.ne'
  norm_num [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders, rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, not_exists.mp half_not_int, reciprocal_sample_csc, reciprocal_sample_sec, reciprocal_sample_sin, reciprocal_sample_cos, reciprocal_sample_tan, hcot, hs, hs.ne', hsC, hiC, hsneC, Complex.one_mem_slitPlane]

theorem rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_instance_real :
    let r := rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "m" then 1 / 2 else if s = "x" ∨ s = "b" then 0 else 1
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have hs : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, div_self hs.ne']
  norm_num [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders, rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, not_exists.mp half_not_int_real, RealFunctions.csc, RealFunctions.sec, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, hcot, hs, hs.ne']

theorem rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_instance_complex :
    let r := rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders
    let env : String → ℂ := fun s => if s = "e" then (Real.pi : ℂ) / 4 else if s = "m" then 1 / 2 else if s = "x" ∨ s = "b" then 0 else 1
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have hs : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hsC : (↑(Real.sqrt 2) / 2 : ℂ) ∈ Complex.slitPlane := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.ofReal_mem_slitPlane.2 hs
  have hiC : ((↑(Real.sqrt 2) / 2 : ℂ)⁻¹) ∈ Complex.slitPlane := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_ofNat] using
      Complex.ofReal_mem_slitPlane.2 (inv_pos.mpr hs)
  have hsneC := Complex.slitPlane_ne_zero hsC
  have hcot : Complex.cot ((Real.pi : ℂ) / 4) = 1 := by
    rw [Complex.cot, reciprocal_sample_sin, reciprocal_sample_cos]
    apply div_self
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.ofReal_ne_zero.mpr hs.ne'
  norm_num [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders, rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, not_exists.mp half_not_int, reciprocal_sample_csc, reciprocal_sample_sec, reciprocal_sample_sin, reciprocal_sample_cos, reciprocal_sample_tan, hcot, hs, hs.ne', hsC, hiC, hsneC, Complex.one_mem_slitPlane]

theorem rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_instance_real :
    let r := rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 4 else if s = "m" then 1 / 2 else if s = "x" ∨ s = "b" then 0 else 1
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have hs : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, div_self hs.ne']
  norm_num [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders, rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, not_exists.mp half_not_int_real, RealFunctions.csc, RealFunctions.sec, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four, hcot, hs, hs.ne']

theorem rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders_instance_complex :
    let r := rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders
    let env : String → ℂ := fun s => if s = "e" then (Real.pi : ℂ) / 4 else if s = "m" then 1 / 2 else if s = "x" ∨ s = "b" then 0 else 1
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have hs : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hsC : (↑(Real.sqrt 2) / 2 : ℂ) ∈ Complex.slitPlane := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.ofReal_mem_slitPlane.2 hs
  have hiC : ((↑(Real.sqrt 2) / 2 : ℂ)⁻¹) ∈ Complex.slitPlane := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_ofNat] using
      Complex.ofReal_mem_slitPlane.2 (inv_pos.mpr hs)
  have hsneC := Complex.slitPlane_ne_zero hsC
  have hcot : Complex.cot ((Real.pi : ℂ) / 4) = 1 := by
    rw [Complex.cot, reciprocal_sample_sin, reciprocal_sample_cos]
    apply div_self
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.ofReal_ne_zero.mpr hs.ne'
  norm_num [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingWithFreelySplitOrders, rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewritingAwayFromBranchCuts,
    DefinedArgumentsWithPowers, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, not_exists.mp half_not_int, reciprocal_sample_csc, reciprocal_sample_sec, reciprocal_sample_sin, reciprocal_sample_cos, reciprocal_sample_tan, hcot, hs, hs.ne', hsC, hiC, hsneC, Complex.one_mem_slitPlane]

end OSR.Rubi
