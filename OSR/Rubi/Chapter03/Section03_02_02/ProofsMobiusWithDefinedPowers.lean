module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules001To019
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.SubstitutionRule

@[expose] public noncomputable section

/-! # Real Möbius substitution on the positive denominator chart -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers : CalculusRule :=
  { rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution with
    id := "integration.rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers"
    legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:3"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "g")))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "c") (.var "i")))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .or (.int (.var "m")) (.gt (.app2 .mul (.var "g") (.pow (.var "b") (.int (-1)))) (.int 0)),
    .gt (.app2 .mul (.var "i") (.pow (.var "d") (.int (-1)))) (.int 0),
    .nint (.var "q"),
    .or (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1)))
      (.gt (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0))] }

def rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers.heads : List HeadSemantics := []

/-- The literal real powers in the Möbius substitution, when the second
order is nonintegral and hence its positive scale forces the denominator positive. -/
theorem rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers.heads rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  change SubstitutionHoldsForAllExponents _ _ rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers.x rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers.conditions rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers.body rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers.result rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers.integrals
        rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers.substs
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hq₂ := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hb := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hd := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 4) rfl))
  have hg := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 5) rfl))
  have hi := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 6) rfl))
  have hni := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 7) rfl))
  have hD := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 8) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0 hq hq₂ hb hd hg hi hni hD
  refine ⟨fun _ => ((env "b") * (env "c") + -((env "a") * (env "d"))) ^ (env "m" + env "q" + 1) *
      ((env "g") * ((env "b"))⁻¹) ^ env "m" * ((env "i") * ((env "d"))⁻¹) ^ env "q",
      fun v => ((env "a") + (env "b") * v) * ((env "c") + (env "d") * v)⁻¹, fun v hF => ?_⟩
  simp only [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers, rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  obtain ⟨⟨k₁, k₅⟩, ⟨⟨hu, k₂⟩, k₃⟩, k₄⟩ := hF
  have hf : (env "f") + (env "g") * v = (env "g") * ((env "b"))⁻¹ * ((env "a") + (env "b") * v) :=
      by field_simp; linear_combination hq
  have h1 := L.pow.ne_zero _ _ k₁
  rw [hf] at h1
  have hW := right_ne_zero_of_mul h1
  have hg0 := left_ne_zero_of_mul h1
  have hh : (env "h") + (env "i") * v = (env "i") * ((env "d"))⁻¹ * ((env "c") + (env "d") * v) :=
      by field_simp; linear_combination hq₂
  have hy : (env "b") + -((env "d") * (((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹)) = ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ := by field_simp; ring
  have hy0 : ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hu)
  have hder : HasStrictDerivAt (fun v => ((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹) (((env "b") * (env "c") + -((env "a") * (env "d"))) * (((env "c") +
      (env "d") * v) ^ 2)⁻¹) v := by
    refine ((hasStrictDerivAt_affine _ _ v).fun_mul
      (show HasStrictDerivAt (fun v => ((env "c") + (env "d") * v)⁻¹) (-(((env "c") +
          (env "d") * v) ^ 2)⁻¹ * (env "d")) v from
        (hasStrictDerivAt_inv hu).comp v (hasStrictDerivAt_affine _ _ v))).congr_deriv ?_
    field_simp; ring
  rw [hy]
  let D := env "b" * env "c" + -(env "a" * env "d")
  let V := env "c" + env "d" * v
  let U := (env "a" + env "b" * v) * V⁻¹
  let G := env "g" * (env "b")⁻¹
  let J := env "i" * (env "d")⁻¹
  let m := env "m"
  let q := env "q"
  have hi' : 0 < J := hi.2
  have hq' : ¬ ∃ k : ℤ, q = k := not_exists.mpr hni
  have hV : 0 < V := by
    have hp : 0 < env "h" + env "i" * v := k₅.resolve_right fun h => hq' h.2
    rw [hh] at hp
    exact pos_of_mul_pos_right hp hi'.le
  have hm' : (∃ j : ℤ, m = j) ∨ 0 < G := hg.elim Or.inl fun h => .inr h.2
  have hG : PowerExtension.real.powDefined G m := hm'.elim (fun h => .inr ⟨hg0, h⟩) Or.inl
  have ht : PowerExtension.real.powDefined U m := by
    rcases hm' with ⟨k, hk⟩ | hp
    · exact .inr ⟨mul_ne_zero hW (inv_ne_zero hu), k, hk⟩
    · rcases k₁ with hn | ⟨_, j, hj⟩
      · rw [hf] at hn
        exact .inl (mul_pos (pos_of_mul_pos_right hn hp.le) (inv_pos.mpr hV))
      · exact .inr ⟨mul_ne_zero hW (inv_ne_zero hu), j, hj⟩
  have hS : (∃ j : ℤ, m + q + 1 = j) ∨ 0 < D := hD
  have hpow₁ : PowerExtension.real.powDefined D (m + q + 1) :=
    hS.elim (fun h => .inr ⟨h0, h⟩) Or.inl
  have hpow₂ : PowerExtension.real.powDefined (D * V⁻¹) (m + q + 2) := by
    rcases hS with ⟨j, hj⟩ | hp
    · exact .inr ⟨hy0, j + 1, by push_cast; linarith⟩
    · exact .inl (mul_pos hp (inv_pos.mpr hV))
  refine ⟨hasDerivAt_const _ _, hu, fun E hE _ => ?_, ⟨⟨ht, ⟨k₂, k₃⟩, k₄⟩, hpow₂, (PowerAlgebraLaws.real_with_heads E).ne_zero _ _ hpow₂⟩,
    _, hder, mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hu)), ?_⟩
  · simp only [hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "c" (by decide)
      (by decide), hE "d" (by decide) (by decide), hE "g" (by decide) (by decide), hE "i"
      (by decide) (by decide), hE "m" (by decide) (by decide), hE "q" (by decide) (by decide), and_true]
    exact ⟨⟨⟨hpow₁, hb, hG⟩, hd, .inl hi'⟩, rfl⟩
  · have huV : U * V = env "a" + env "b" * v := by dsimp [U]; field_simp
    rw [hf, hh, ← huV]
    have hUV : U * V * (env "c" + env "d" * v)⁻¹ = U := by change U * V * V⁻¹ = U; exact mul_inv_cancel_right₀ hu U
    rw [hUV]
    generalize (PowerExtension.realWithHeads E).pow (env "A" + env "B" * (FieldInterpretation.real.withHeadInterpretation E).ln
      (env "e" * (PowerExtension.realWithHeads E).pow U (env "n"))) (env "p") = T
    change (G * (U * V)) ^ m * (J * V) ^ q * T =
      D ^ (m + q + 1) * G ^ m * J ^ q * (U ^ m * T * ((D * V⁻¹) ^ (m + q + 2))⁻¹ * (D * (V ^ (2 : ℕ))⁻¹))
    have prod₁ : (G * (U * V)) ^ m = G ^ m * U ^ m * V ^ m := by
      rcases ht with hp | ⟨_, k, hk⟩
      · rcases hm' with ⟨j, hj⟩ | hG'
        · simp [hj, Real.rpow_intCast, mul_zpow, mul_assoc]
        · rw [Real.mul_rpow hG'.le (mul_nonneg hp.le hV.le), Real.mul_rpow hp.le hV.le, mul_assoc]
      · simp [hk, Real.rpow_intCast, mul_zpow, mul_assoc]
    have den : (D * V⁻¹) ^ (m + q + 2) = D ^ (m + q + 1) * D * (V ^ (m + q + 2))⁻¹ := by
      rcases hS with ⟨j, hj⟩ | hp
      · have he : m + q + 2 = ((j + 1 : ℤ) : ℝ) := by push_cast; linarith
        rw [hj, he, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow, inv_zpow, zpow_add_one₀ h0]
      · rw [Real.mul_rpow hp.le (inv_nonneg.mpr hV.le), Real.inv_rpow hV.le,
          show m + q + 2 = (m + q + 1) + 1 by ring, Real.rpow_add_one hp.ne']
    have vpow : V ^ (m + q + 2) = V ^ m * V ^ q * V ^ (2 : ℕ) := by
      rw [Real.rpow_add hV, Real.rpow_add hV, Real.rpow_two]
    rw [prod₁, Real.mul_rpow hi'.le hV.le, den, vpow]
    have hDz : D ^ (m + q + 1) ≠ 0 := (PowerAlgebraLaws.real_with_heads E).ne_zero _ _ hpow₁
    have hmz := (Real.rpow_pos_of_pos hV m).ne'
    have hqz := (Real.rpow_pos_of_pos hV q).ne'
    have hD0 : D ≠ 0 := h0
    field_simp [hDz, hD0]

/-- Both weight orders can be a half: the written source at x=1 has
both weights positive, and both constant scales are one. -/
theorem rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers_instance_real :
    let env : String → ℝ := fun v => if v = "c" ∨ v = "h" then 2
      else if v = "m" ∨ v = "q" then 1 / 2 else if v = "n" ∨ v = "p" then 0 else 1
    AllConditionsHold .real .real env rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers.conditions ∧
      TermIsDefined .real .real env rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers.body := by
  have hhalf (k : ℤ) : ¬ (1 : ℝ) / 2 = k := by
    intro hk
    have h : (2 : ℝ) * k = 1 := by linarith
    have hi : 2 * k = 1 := by exact_mod_cast h
    omega
  norm_num [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionWithDefinedMobiusPowers,
    rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, FieldInterpretation.real,
    PowerExtension.real, intValue?_eq_some_iff, hhalf, Real.rpow_zero]

end OSR.Rubi
