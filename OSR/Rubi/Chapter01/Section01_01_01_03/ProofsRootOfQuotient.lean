module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules007To080AndUnreleasedRules071To073AndVersion4_16Rules007To068
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.1.1.3: substitution of a root of a quotient

Rules with `y = ((a + b x)/(c + d x))^(1/k)`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hD : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution.conditions rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution.body rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution.result rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution.integrals rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "m" = q₀ → _ := fun A q₀ hq => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := P) hD (A := A) (m := "m") hq
  simp only [rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution] at hc hF ⊢
  read_rule at hc hF den ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨⟨q, hq⟩, hn, Δ0⟩ := hc
  obtain ⟨d1, d2⟩ := den (fun _ => m) q hq
  have k0 : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hqd : m = q.num * (q.den : 𝕜)⁻¹ := by rw [hq, Rat.cast_def, div_eq_mul_inv]
  have e1 : (q.den : 𝕜) * (m + 1) + -1 = ((q.num + q.den - 1 : ℤ) : 𝕜) := by
    rw [hqd]; push_cast; field_simp; ring
  have e3 : ∀ u : 𝕜, P.pow u (q.den : 𝕜) = u ^ q.den := fun u => by simpa using L.pow.pow_int u q.den
  simp only [d1, d2, one_mul, mul_one, true_and, e1, e3, L.pow.pow_int] at hF ⊢
  refine ⟨(q.den : 𝕜), fun v => (q.den : 𝕜)⁻¹ * (P.pow (a + b * v) (q.den : 𝕜)⁻¹ * (P.pow (c + d * v) (q.den : 𝕜)⁻¹)⁻¹) *
    (b * c + -1 * a * d) * (a + b * v)⁻¹ * (c + d * v)⁻¹, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨⟨h1, h2⟩, E0⟩ := hv
  have A0 := L.pow.ne_zero _ _ h1
  have C0 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (c + d * v) m := by
    have := (L.alg.mul_int _ _ (-1) h2).1
    exact L.pow.defined_of_eq_add_int (-1) this (by push_cast; linear_combination hn)
  have w1 := L.alg.root_defined L.pow (hq ▸ h1)
  have r1 := L.alg.root_defined L.pow (hq ▸ h3)
  have W0 := L.alg.ne_zero _ _ w1
  have R0 := L.alg.ne_zero _ _ r1
  have pk : ∀ {u : 𝕜}, P.powDefined u (q.den : 𝕜)⁻¹ → P.pow u (q.den : 𝕜)⁻¹ ^ q.den = u := fun {u} h => by
    have := (L.alg.mul_int _ _ q.den h).2
    rwa [zpow_natCast, Int.cast_natCast, inv_mul_cancel₀ k0, L.pow.pow_one, eq_comm] at this
  have hW := pk w1
  have hR := pk r1
  have p1 : P.pow (a + b * v) m = P.pow (a + b * v) (q.den : 𝕜)⁻¹ ^ q.num := by
    rw [← (L.alg.mul_int _ _ q.num w1).2]; congr 1; rw [hqd, mul_comm]
  have p2 : P.pow (c + d * v) n = P.pow (c + d * v) (q.den : 𝕜)⁻¹ ^ (-q.num - q.den) := by
    rw [← (L.alg.mul_int _ _ (-q.num - q.den) r1).2]
    congr 1
    push_cast
    have : n = -m - 1 := by linear_combination hn
    rw [this, hqd]; field_simp
  have dl : ∀ α β : 𝕜, HasStrictDerivAt (fun w => α + β * w) β v := fun α β =>
    (((hasStrictDerivAt_id v).const_mul β).const_add α).congr_deriv (by simp)
  have hdW := hasStrictDerivAt_powerExtension_comp L.pow (dl a b) w1
  have hdR := hasStrictDerivAt_powerExtension_comp L.pow (dl c d) r1
  have hd := (hdW.fun_mul ((hasStrictDerivAt_inv R0).comp v hdR)).congr_deriv
    (g' := (q.den : 𝕜)⁻¹ * (P.pow (a + b * v) (q.den : 𝕜)⁻¹ * (P.pow (c + d * v) (q.den : 𝕜)⁻¹)⁻¹) *
      (b * c + -1 * a * d) * (a + b * v)⁻¹ * (c + d * v)⁻¹) (by
      simp only [Function.comp]
      generalize P.pow (a + b * v) (q.den : 𝕜)⁻¹ = W at *
      generalize P.pow (c + d * v) (q.den : 𝕜)⁻¹ = R at *
      generalize eA : a + b * v = A at A0 ⊢
      generalize eC : c + d * v = C at C0 ⊢
      field_simp
      rw [← eA, ← eC]
      ring)
  have key : b * e + -1 * a * f + -1 * (d * e + -1 * c * f) *
      (P.pow (a + b * v) (q.den : 𝕜)⁻¹ * (P.pow (c + d * v) (q.den : 𝕜)⁻¹)⁻¹) ^ q.den =
      (b * c + -1 * a * d) * (e + f * v) * (c + d * v)⁻¹ := by
    rw [mul_pow, inv_pow, hW, hR]
    linear_combination -(b * e - a * f) * mul_inv_cancel₀ C0
  have y0 := mul_ne_zero W0 (inv_ne_zero R0)
  have y1 : P.powDefined (P.pow (a + b * v) (q.den : 𝕜)⁻¹ * (P.pow (c + d * v) (q.den : 𝕜)⁻¹)⁻¹) (q.den : 𝕜) := by
    simpa using L.pow.int_defined _ q.den y0
  have k1 : (b * c + -1 * a * d) * (e + f * v) * (c + d * v)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero Δ0 E0) (inv_ne_zero C0)
  have k2 := mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero k0) y0) Δ0) (mul_ne_zero (inv_ne_zero A0) (inv_ne_zero C0))
  rw [← mul_assoc] at k2
  rw [key]
  refine ⟨⟨⟨⟨k0, .inr w1⟩, ⟨k0, .inr r1⟩, R0⟩, hd, k2⟩, rfl, ⟨.inr (L.pow.int_defined _ _ y0), y1, k1⟩, ?_⟩
  rw [p1, p2]
  have z1 : (P.pow (a + b * v) (q.den : 𝕜)⁻¹ * (P.pow (c + d * v) (q.den : 𝕜)⁻¹)⁻¹) ^ (q.num + q.den - 1) *
      (P.pow (a + b * v) (q.den : 𝕜)⁻¹ * (P.pow (c + d * v) (q.den : 𝕜)⁻¹)⁻¹) =
      P.pow (a + b * v) (q.den : 𝕜)⁻¹ ^ q.num * (a + b * v) * P.pow (c + d * v) (q.den : 𝕜)⁻¹ ^ (-q.num - q.den) := by
    rw [← zpow_add_one₀ y0, sub_add_cancel, mul_zpow, inv_zpow', zpow_add₀ W0, zpow_natCast, hW]
    congr 2; ring
  generalize P.pow (a + b * v) (q.den : 𝕜)⁻¹ * (P.pow (c + d * v) (q.den : 𝕜)⁻¹)⁻¹ = Y at y0 z1 ⊢
  generalize Y ^ (q.num + q.den - 1) = Z at z1 ⊢
  generalize P.pow (c + d * v) (q.den : 𝕜)⁻¹ ^ (-q.num - q.den) = R' at z1 ⊢
  generalize P.pow (a + b * v) (q.den : 𝕜)⁻¹ ^ q.num = W' at z1 ⊢
  generalize b * c + -1 * a * d = Δ at Δ0 ⊢
  generalize a + b * v = A at A0 z1 ⊢
  generalize c + d * v = C at C0 ⊢
  generalize e + f * v = E at E0 ⊢
  field_simp
  linear_combination -z1

theorem rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution.heads rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (hE Heads.denominator (by simp [rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution.heads rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (hE Heads.denominator (by simp [rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hD : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution.conditions rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution.body rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution.result rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution.integrals rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution.substs :=
  rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution_holds_of_laws L hD

theorem rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution.heads rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (hE Heads.denominator (by simp [rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution.heads rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (hE Heads.denominator (by simp [rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution.heads]) _ rfl)⟩

end OSR.Rubi
