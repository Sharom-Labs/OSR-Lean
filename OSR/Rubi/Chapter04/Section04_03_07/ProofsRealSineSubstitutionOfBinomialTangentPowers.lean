module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_07.StatedRules002To023
import OSR.FractionalPower.WithExt
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigCarry

@[expose] public section
noncomputable section

/-! # The real sine substitution for a secant and a binomial in tangent -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Scaling a real power by a positive factor preserves its domain and its value. -/
private theorem real_binomial_scale {B D p : ℝ} (hD : 0 < D)
    (hB : 0 < B ∨ B ≠ 0 ∧ ∃ j : ℤ, p = j) :
    (0 < B * D ∨ B * D ≠ 0 ∧ ∃ j : ℤ, p = j) ∧
      (B * D) ^ p = B ^ p * D ^ p := by
  rcases hB with hB | ⟨hB, j, rfl⟩
  · exact ⟨.inl (mul_pos hB hD), Real.mul_rpow hB.le hD.le⟩
  · exact ⟨.inr ⟨mul_ne_zero hB hD.ne', j, rfl⟩, by rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]⟩

private theorem real_sine_binomial_identity (a b S C p : ℝ) (j k : ℤ)
    (hc : C ≠ 0)
    (hB : 0 < a + b * (S * C⁻¹) ^ (2 * k) ∨ a + b * (S * C⁻¹) ^ (2 * k) ≠ 0 ∧ ∃ l : ℤ, p = l) :
    let D := C ^ 2
    let B := a + b * (S * C⁻¹) ^ (2 * k)
    let A := b * S ^ (2 * k) + a * D ^ k
    (0 < A ∨ A ≠ 0 ∧ ∃ l : ℤ, p = l) ∧
      C⁻¹ ^ (2 * j + 1) * B ^ p = A ^ p * (D ^ ((j : ℝ) + 1 + k * p))⁻¹ * C := by
  dsimp only
  have hD : 0 < C ^ 2 := sq_pos_of_ne_zero hc
  have hSq : (C ^ 2) ^ k = C ^ (2 * k) := by simpa only [zpow_ofNat] using (zpow_mul C (2 : ℤ) k).symm
  have hA : b * S ^ (2 * k) + a * (C ^ 2) ^ k =
      (a + b * (S * C⁻¹) ^ (2 * k)) * (C ^ 2) ^ k := by
    rw [mul_zpow, inv_zpow, hSq]
    field_simp [zpow_ne_zero (2*k) hc]
    ring
  rw [hA]
  obtain ⟨hd, hv⟩ := real_binomial_scale (zpow_pos hD k) hB
  refine ⟨hd, ?_⟩
  rw [hv, ← Real.rpow_intCast (C ^ 2) k, ← Real.rpow_mul hD.le,
    Real.rpow_add hD ((j : ℝ) + 1) ((k : ℝ) * p), mul_inv_rev]
  have hj : (C ^ 2) ^ ((j : ℝ) + 1) = C ^ (2 * (j + 1)) := by
    rw [← Int.cast_one, ← Int.cast_add, Real.rpow_intCast]
    simpa only [zpow_ofNat] using (zpow_mul C (2 : ℤ) (j + 1)).symm
  rw [hj, inv_zpow]
  have hK := Real.rpow_pos_of_pos hD ((k : ℝ) * p)
  rw [show (2 * (j + 1) : ℤ) = (2 * j + 1) + 1 by ring, zpow_add₀ hc, zpow_one]
  rw [show (2 * j + 1 + 1 : ℤ) = 2 * j + 2 by ring, zpow_add₀ hc, zpow_ofNat]
  field_simp [hK.ne', zpow_ne_zero (2*j) hc]

/-- Over the reals the extracted square is positive, so p need not be integral. -/
def rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitutionAtArbitraryRealBinomialOrder : CalculusRule := { rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution with
  id := "integration.rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitutionAtArbitraryRealBinomialOrder"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.7 (d trig)^m (a+b (c tan)^n)^p:23"
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitutionAtArbitraryRealBinomialOrder.heads : List HeadSemantics := []

theorem rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitutionAtArbitraryRealBinomialOrder_holds_real :
    rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitutionAtArbitraryRealBinomialOrder.HoldsForAllExponentsWithHeads rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitutionAtArbitraryRealBinomialOrder.heads .real := by
  refine ⟨by simp [rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitutionAtArbitraryRealBinomialOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let K := PowerDerivativeLaws.realWithHeads E
  refine substitutionHoldsForAllExponents_of_local (I := I) (P := P) fun env hc t hF => ?_
  obtain ⟨j, hj⟩ := exists_odd_int_eq_parameter K (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
  obtain ⟨k, hk⟩ := exists_even_int_eq_parameter K (n := "n") (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hf : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hz := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, true_and] at hz
  obtain ⟨hzd, hz0⟩ := hz
  let z := I.ext.fn "ff" [env "e", env "f"]
  let u := fun v => env "e" + env "f" * v
  refine ⟨z * (env "f")⁻¹, Real.cos (u t) * env "f" * z⁻¹, ?_⟩
  simp (disch := first | decide | norm_num) [rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitutionAtArbitraryRealBinomialOrder,
    rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution,
    I, P, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    Expr.closed, PowerExtension.realWithHeads,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff,
    RealFunctions.sec, Real.tan_eq_sin_div_cos, div_eq_mul_inv, Real.rpow_neg_one,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hF ⊢
  have hz' : z ≠ 0 := by simpa only [Int.cast_zero] using hz0
  have hzE : E.fn "ff" [env "e", env "f"] = z := rfl
  change E.fnDefined "ff" [env "e", env "f"] at hzd
  have hcos : ∀ᶠ v in 𝓝 t, Real.cos (u v) ≠ 0 := hF.1.1
  have hsin : ∀ᶠ v in 𝓝 t, Real.sin (u v) ≠ 0 := hF.2.1.2.mono fun v h => by
    rcases h with h | h
    · exact left_ne_zero_of_mul h.ne'
    · exact h.1.1
  have hS (v : ℝ) : z * (Real.sin (u v) * z⁻¹) = Real.sin (u v) := by field_simp
  have hS2 (v : ℝ) : z ^ 2 * (Real.sin (u v) * z⁻¹) ^ 2 = Real.sin (u v) ^ 2 := by field_simp
  have hD (v : ℝ) : 1 + -(Real.sin (u v) ^ 2) = Real.cos (u v) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (u v)]
  have hhalf : env "n" * 2⁻¹ = (k : ℝ) := by rw [hk]; push_cast; ring
  have horder : (env "m" + env "n" * env "p" + 1) * 2⁻¹ = (j : ℝ) + 1 + (k : ℝ) * env "p" := by
    rw [hj, hk]; push_cast; ring
  dsimp only [u] at hS hS2 hD ⊢
  simp only [hzE, hS, hS2, hD, hhalf, horder]
  simp only [hj, hk, Real.rpow_intCast]
  have binomialNear := (hcos.and hF.2.2).mono fun v ⟨hcv, hB⟩ => by
    rw [hk, Real.rpow_intCast] at hB
    exact real_sine_binomial_identity (env "a") (env "b") (Real.sin (u v))
      (Real.cos (u v)) (env "p") j k hcv hB
  have ht := binomialNear.self_of_nhds.2
  have hCpos : ∀ᶠ v in 𝓝 t, 0 < Real.cos (u v) ^ 2 := hcos.mono fun _ h => sq_pos_of_ne_zero h
  have hSlt : ∀ᶠ v in 𝓝 t, Real.sin (u v) ^ 2 < 1 := hCpos.mono fun v h => by
    linarith [Real.sin_sq_add_cos_sq (u v)]
  have hDen : ∀ᶠ v in 𝓝 t, (Real.cos (u v) ^ 2) ^ ((j : ℝ) + 1 + (k : ℝ) * env "p") ≠ 0 :=
    hCpos.mono fun _ h => (Real.rpow_pos_of_pos h _).ne'
  have hPos := binomialNear.mono fun _ h => h.1
  refine ⟨⟨hzd, .inl hz'⟩, (RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") t).mul_const _,
    ⟨⟨hcos.self_of_nhds, hf⟩, hz'⟩, ?_⟩
  refine ⟨⟨⟨⟨⟨hzd, ?_⟩, hzd, ?_⟩, hPos⟩, ⟨hzd, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact hsin.mono fun _ h => Or.inr ⟨⟨hz', h, hz'⟩, 2 * k, rfl⟩
  · exact hSlt.mono fun _ h => Or.inl h
  · exact hSlt.mono fun _ h => Or.inl h
  · exact hDen.mono fun _ h => Or.inl h
  · dsimp only [u] at ht
    rw [ht]
    have hcoeff : z * z⁻¹ * (env "f" * (env "f")⁻¹) = 1 := by
      rw [mul_inv_cancel₀ hz', mul_inv_cancel₀ hf, mul_one]
    generalize (env "b" * Real.sin (env "e" + env "f" * t) ^ (2*k) +
      env "a" * (Real.cos (env "e" + env "f" * t) ^ 2) ^ k) ^ env "p" = A
    generalize ((Real.cos (env "e" + env "f" * t) ^ 2) ^ ((j : ℝ) + 1 + (k : ℝ) * env "p"))⁻¹ = D
    generalize Real.cos (env "e" + env "f" * t) = C
    linear_combination -(A * D * C) * hcoeff
  · intro Φ v
    exact ⟨⟨hzd, .inl ⟨-1, by norm_num, fun _ => hf⟩⟩, .inl (.inl trivial)⟩

theorem rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitutionAtArbitraryRealBinomialOrder_instance_real :
    let r := rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitutionAtArbitraryRealBinomialOrder
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun s => if s = "x" then 0 else if s = "e" then Real.pi / 4
      else if s = "n" then 2 else if s = "p" then 1 / 2 else 1
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  norm_num [rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitutionAtArbitraryRealBinomialOrder, rubi04_03_07Rule020SecPowerTimesPowerOfBinomialInTanSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, DefinedArgumentsWithPowers, evalArgumentsWithPowers, RealFunctions.sec, hcos,
    Real.tan_pi_div_four, intValue?_eq_some_iff]

end OSR.Rubi
