module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.StatedRules003To029
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution

import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.ReciprocalTrigCutInstances
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigCarry

@[expose] public section
noncomputable section

/-! # A cosine substitution for a binomial at arbitrary secant order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Reciprocal secant and cosine powers agree in value and domain. Only the
outer binomial order needs to be integral for the written factorization. -/
def rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder : CalculusRule :=
  { rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution with
    id := "integration.rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:24"
    conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder.heads : List HeadSemantics := []

private theorem cosine_binomial_value {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (J : PowerIdentities I P) {a b n c : 𝕜} (p : ℤ)
    (h : P.powDefined c⁻¹ n) (hB : P.powDefined (a + b * P.pow c⁻¹ n) p) :
    P.powDefined c n ∧ P.powDefined (b + a * P.pow c n) p ∧ P.powDefined c (n * p) ∧
      P.pow c (n * p) ≠ 0 ∧
      P.pow (a + b * P.pow c⁻¹ n) p = P.pow (b + a * P.pow c n) p * (P.pow c (n * p))⁻¹ := by
  obtain ⟨hc, hv⟩ := L.pow_reciprocal J h
  rw [inv_inv] at hc hv
  obtain ⟨hd, he⟩ := L.alg.mul_int c n p hc
  have h0 := L.pow_ne hc
  have hA : (a + b * P.pow c⁻¹ n) * P.pow c n = b + a * P.pow c n := by
    rw [hv, add_mul, mul_assoc b, mul_inv_cancel₀ (L.pow_ne h), mul_one, add_comm]
  have ha0 : a + b * P.pow c⁻¹ n ≠ 0 := L.pow.ne_zero _ _ hB
  have ha0 := hA ▸ mul_ne_zero ha0 h0
  refine ⟨hc, L.pow.int_defined _ p ha0, hd, L.pow_ne hd, ?_⟩
  rw [← hA, L.pow.pow_int, L.pow.pow_int, he, mul_zpow, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ h0), mul_one]

set_option maxHeartbeats 650000 in
private theorem cosine_binomial_substitution {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (J : PowerIdentities I P) (T : TrigStrictDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder.conditions
      rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder.body
      rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder.result
      rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder.integrals
      rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder.substs := by
  refine substitutionHoldsForAllExponents_of_local (I := I) (P := P) fun env hc t hF => ?_
  obtain ⟨j, hj⟩ := exists_odd_int_eq_parameter L.pow (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
  obtain ⟨p, hp⟩ : ∃ p : ℤ, env "p" = p := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun _ => (I.toInt?_eq ..).1
  have hz := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, true_and, Int.cast_zero] at hz
  have hf : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
  let z := I.ext.fn "ff" [env "e", env "f"]
  let u := fun v => env "e" + env "f" * v
  have hz0 : z ≠ 0 := hz.2
  have hzd : I.ext.fnDefined "ff" [env "e", env "f"] := hz.1
  refine ⟨-z * (env "f")⁻¹, -I.sin (u t) * env "f" * z⁻¹, ?_⟩
  simp (config := {decide := true}) only [rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder,
    rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, Function.update_self, Function.update_of_ne,
    ne_eq, true_and, and_true, ite_true, ite_false, Int.cast_one, Int.cast_neg,
    Int.cast_ofNat, L.pow.pow_neg_one, L.pow.pow_two, neg_one_mul, false_and, false_or, L.fn.sec_eq,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup, beq_self_eq_true] at hF ⊢
  have hj' : (env "m" + -1) * (2 : 𝕜)⁻¹ = (j : 𝕜) := by
    rw [hj]; push_cast; ring
  have hS (v : 𝕜) : z * (I.cos (u v) * z⁻¹) = I.cos (u v) := by field_simp
  have hS2 (v : 𝕜) : z ^ 2 * (I.cos (u v) * z⁻¹) ^ 2 = I.cos (u v) ^ 2 := by field_simp
  have hD (v : 𝕜) : 1 + -(z ^ 2) * (I.cos (u v) * z⁻¹) ^ 2 = I.sin (u v) ^ 2 := by
    rw [neg_mul, hS2]

    linear_combination -(L.fn.sq (u v))
  dsimp only [u] at hS hD ⊢
  have hzE : I.ext.fn "ff" [env "e", env "f"] = z := rfl
  simp only [hzE, hS, hD, hj', hp] at hF ⊢
  have hinv (w : 𝕜) (hw : w ≠ 0) :
      (∃ k : ℤ, I.toInt? (-1) = some k ∧ (k < 0 → w ≠ 0)) ∨ P.powDefined w (-1) :=
    Or.inl ⟨-1, (I.toInt?_eq ..).2 (by norm_num), fun _ => hw⟩
  have hsq (w : 𝕜) :
      (∃ k : ℤ, I.toInt? 2 = some k ∧ (k < 0 → w ≠ 0)) ∨ P.powDefined w 2 :=
    Or.inl ⟨2, (I.toInt?_eq ..).2 (by norm_num), by norm_num⟩
  have hsin := hF.mono fun v h => L.pow.ne_zero _ _ h.1
  have hbin := hF.mono fun v h => cosine_binomial_value L J p h.2.1.2 h.2.2
  refine ⟨.of_forall fun _ => ⟨hzd, hinv _ hz0⟩,
    (((T.cos _).comp t (hasStrictDerivAt_affine _ _ _)).mul_const z⁻¹),
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hsin.self_of_nhds) hf) (inv_ne_zero hz0), ?_, ?_, ?_⟩
  · filter_upwards [hsin, hbin] with v hs hb
    exact ⟨⟨⟨⟨⟨hzd, hsq _⟩, hsq _⟩, hinv _ (by norm_num), L.pow.int_defined _ j (pow_ne_zero _ hs)⟩,
      ⟨hzd, hb.1⟩, hb.2.1⟩, ⟨hzd, hb.2.2.1⟩, hinv _ hb.2.2.2.1⟩
  · rw [hbin.self_of_nhds.2.2.2.2, hj, L.pow.pow_int, L.pow.pow_int]
    have hw := hsin.self_of_nhds
    generalize I.sin (env "e" + env "f" * t) = w at hw ⊢
    rw [zpow_add₀ hw, zpow_one, L.pow.pow_int, show (w ^ 2) ^ j = w ^ (2 * j) by simpa only [zpow_ofNat] using (zpow_mul w (2 : ℤ) j).symm]
    field_simp
  · intro Φ v
    exact ⟨⟨hzd, hinv _ hf⟩, trivial⟩

theorem rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder_holds_real :
    rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder.HoldsForAllExponentsWithHeads rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder.heads .real := by
  refine ⟨by simp [rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact cosine_binomial_substitution (InterpretationLaws.realWithHeads E)
    (PowerIdentities.realWithHeads E) (TrigStrictDerivativeLaws.realWithHeads E)

theorem rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder_instance_real :
    let r := rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun s => if s = "x" ∨ s = "b" then 0 else if s = "e" then Real.pi / 4
      else if s = "n" then 1 / 2 else 1
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  norm_num [rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder, rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    Real.sin_pi_div_four, Real.cos_pi_div_four, RealFunctions.sec, intValue?_eq_some_iff]

theorem rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder_holds_complex :
    rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder.HoldsForAllExponentsWithHeads rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact cosine_binomial_substitution (InterpretationLaws.complexWithHeads E)
    (PowerIdentities.complexWithHeads E) (TrigStrictDerivativeLaws.complexWithHeads E)

theorem rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder_instance_complex :
    let r := rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun s => if s = "x" ∨ s = "b" then 0 else if s = "e" then Real.pi / 4
      else if s = "n" then 1 / 2 else 1
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  norm_num [rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitutionAtArbitrarySecantOrder, rubi04_05_07Rule014SinPowerTimesPowerOfBinomialInSecSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    reciprocal_sample_sin, reciprocal_sample_cos, reciprocal_sample_sec, intValue?_eq_some_iff]
  exact Or.inl (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [Complex.div_ofNat_re])))

end OSR.Rubi
