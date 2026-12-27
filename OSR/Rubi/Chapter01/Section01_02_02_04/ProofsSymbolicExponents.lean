module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To022OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules105To109AndUnreleasedRules090To091AndVersion4_16Rules007To043OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedSymbolicExponents
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-!
# Rubi section 1.2.2.4: substitutions with symbolic exponents

The factor in front of the new integral need only be constant near each point (`InterpretationLaws.substitution_holds_with_locally_constant_factor`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v, P.powDefined v (env "m") → v ≠ 0 ∧
      P.powDefined (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹) ∧ P.pow v (env "m") = v * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹))
    : SubstitutionHoldsForAllExponents I P "x" cs rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.body rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.integrals rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  have hm := hs env hc
  simp only [rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution] at hF ⊢
  read_rule at hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at hm hF ⊢
  refine ⟨2⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨v0, h1, h2⟩ := hm v (by simp only [hv])
  have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, by simp, ?_, ?_⟩
  · simp only [hv, h4, h1, and_self]
  · rw [h2, h4]
    field_simp

theorem rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_real : rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .real := by
  refine rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.real (fun env hc v h => ?_)
  simp only [rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution] at hc
  read_rule at hc
  exact InterpretationLaws.real.pow_eq_mul_sq_pow_of_odd hc h

theorem rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_complex : rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex (fun env hc v h => ?_)
  simp only [rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution] at hc
  read_rule at hc
  exact InterpretationLaws.complex.pow_eq_mul_sq_pow_of_odd hc h

theorem rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionRealExponents_holds_real : rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionRealExponents.HoldsForAllExponents .real := by
  refine rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.real (fun env hc v h => ?_)
  simp only [rubi01_02_02_04Version4_16Rule007XPowerTimesQuadraticBinomialPowerTimesQuarticTrinomialPowerSubstitutionRealExponents] at hc
  read_rule at hc
  exact pow_eq_mul_sq_pow_real FieldInterpretation.real.ext hc h

theorem rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v, P.powDefined v (env "m") → v ≠ 0 ∧
      P.powDefined (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹) ∧ P.pow v (env "m") = v * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹))
    (hq : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v, v ≠ 0 → ∀ q, P.powDefined (env "e" * v ^ 2) q →
      P.powDefined (env "e") ((env "m" + -1 * 1) * 2⁻¹) ∧ P.powDefined (env "e" * v ^ 2) (q + (env "m" + -1 * 1) * 2⁻¹) ∧
      P.pow (env "e" * v ^ 2) (q + (env "m" + -1 * 1) * 2⁻¹) =
        P.pow (env "e" * v ^ 2) q * (P.pow (env "e") ((env "m" + -1 * 1) * 2⁻¹) * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹)))
    : SubstitutionHoldsForAllExponents I P "x" cs rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution.body rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution.integrals rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  have hm := hs env hc
  have hk := hq env hc
  simp only [rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution] at hF ⊢
  read_rule at hF ⊢
  generalize env "m" = m, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at hm hF hk ⊢
  refine ⟨(2 * P.pow e ((m + -1 * 1) * 2⁻¹))⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨v0, h1, h2⟩ := hm v (by simp only [hv])
  have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  obtain ⟨k1, k2, k3⟩ := hk v v0 q (by simp only [hv])
  have k4 := L.alg.ne_zero _ _ k1
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, ?_, ?_, ?_⟩
  · simp only [k1, k4, mul_eq_zero, OfNat.ofNat_ne_zero, or_self, not_false_eq_true, and_self, one_mul]
  · simp only [hv, h4, k2, or_true, and_self]
  · rw [h2, h4, k3]
    generalize P.pow e ((m + -1 * 1) * 2⁻¹) = K at *
    generalize P.pow (v ^ 2) ((m + -1 * 1) * 2⁻¹) = K' at *
    field_simp

theorem rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution_holds_real : rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .real := by
  refine rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.real (fun env hc v h => ?_) fun env hc v v0 q h => ?_
  all_goals simp only [rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution] at hc
  all_goals read_rule at hc
  · exact InterpretationLaws.real.pow_eq_mul_sq_pow_of_odd hc.1 h
  · exact InterpretationLaws.real.scaled_pow_add_of_integer_exponent hc.1 h

theorem rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution_holds_complex : rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex (fun env hc v h => ?_) fun env hc v v0 q h => ?_
  all_goals simp only [rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution] at hc
  all_goals read_rule at hc
  · exact InterpretationLaws.complex.pow_eq_mul_sq_pow_of_odd hc.1 h
  · exact InterpretationLaws.complex.scaled_pow_add_of_integer_exponent hc.1 h

theorem rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitutionRealExponents_holds_real : rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitutionRealExponents.HoldsForAllExponents .real := by
  refine rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.real (fun env hc v h => ?_) fun env hc v v0 q h => ?_
  all_goals simp only [rubi01_02_02_04Rule003TwoXPowersTimesQuarticTrinomialPowerSubstitutionRealExponents] at hc
  all_goals read_rule at hc
  · exact pow_eq_mul_sq_pow_real FieldInterpretation.real.ext hc.1 h
  · exact hc.2.1.elim (fun h1 => InterpretationLaws.real.scaled_pow_add_of_integer_exponent h1 h) fun h1 => scaled_pow_add_real_of_pos FieldInterpretation.real.ext h1 (by positivity)

theorem rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {cs : List Condition}
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v, P.powDefined v (env "m") → v ≠ 0 ∧
      P.powDefined (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹) ∧ P.pow v (env "m") = v * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹))
    (hq : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v, v ≠ 0 → ∀ q, P.powDefined (env "e" * v ^ 2) q →
      P.powDefined (env "e") ((env "m" + -1 * 1) * 2⁻¹) ∧ P.powDefined (env "e" * v ^ 2) (q + (env "m" + -1 * 1) * 2⁻¹) ∧
      P.pow (env "e" * v ^ 2) (q + (env "m" + -1 * 1) * 2⁻¹) =
        P.pow (env "e" * v ^ 2) q * (P.pow (env "e") ((env "m" + -1 * 1) * 2⁻¹) * P.pow (v ^ 2) ((env "m" + -1 * 1) * 2⁻¹)))
    : SubstitutionHoldsForAllExponents I P "x" cs rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution.body rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution.result rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution.integrals rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  have hm := hs env hc
  have hk := hq env hc
  simp only [rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution] at hF ⊢
  read_rule at hF ⊢
  generalize env "m" = m, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at hm hF hk ⊢
  refine ⟨(2 * P.pow e ((m + -1 * 1) * 2⁻¹))⁻¹, fun v => 2 * v, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨v0, h1, h2⟩ := hm v (by simp only [hv])
  have h4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  obtain ⟨k1, k2, k3⟩ := hk v v0 q (by simp only [hv])
  have k4 := L.alg.ne_zero _ _ k1
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero v0⟩, ?_, ?_, ?_⟩
  · simp only [k1, k4, mul_eq_zero, OfNat.ofNat_ne_zero, or_self, not_false_eq_true, and_self, one_mul]
  · simp only [hv, h4, k2, or_true, and_self]
  · rw [h2, h4, k3]
    generalize P.pow e ((m + -1 * 1) * 2⁻¹) = K at *
    generalize P.pow (v ^ 2) ((m + -1 * 1) * 2⁻¹) = K' at *
    field_simp

theorem rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution_holds_real : rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution.HoldsForAllExponents .real := by
  refine rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution_holds_of_laws InterpretationLaws.real (fun env hc v h => ?_) fun env hc v v0 q h => ?_
  all_goals simp only [rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution] at hc
  all_goals read_rule at hc
  · exact InterpretationLaws.real.pow_eq_mul_sq_pow_of_odd hc.1 h
  · exact InterpretationLaws.real.scaled_pow_add_of_integer_exponent hc.1 h

theorem rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution_holds_complex : rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex (fun env hc v h => ?_) fun env hc v v0 q h => ?_
  all_goals simp only [rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution] at hc
  all_goals read_rule at hc
  · exact InterpretationLaws.complex.pow_eq_mul_sq_pow_of_odd hc.1 h
  · exact InterpretationLaws.complex.scaled_pow_add_of_integer_exponent hc.1 h

theorem rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitutionRealExponents_holds_real : rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitutionRealExponents.HoldsForAllExponents .real := by
  refine rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitution_holds_of_laws InterpretationLaws.real (fun env hc v h => ?_) fun env hc v v0 q h => ?_
  all_goals simp only [rubi01_02_02_04Rule004TwoXPowersTimesQuarticBinomialPowerSubstitutionRealExponents] at hc
  all_goals read_rule at hc
  · exact pow_eq_mul_sq_pow_real FieldInterpretation.real.ext hc.1 h
  · exact hc.2.1.elim (fun h1 => InterpretationLaws.real.scaled_pow_add_of_integer_exponent h1 h) fun h1 => scaled_pow_add_real_of_pos FieldInterpretation.real.ext h1 (by positivity)

end OSR.Rubi
