module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules055To094OfPowerTimesPowersOfSinOrCosOfBinomial
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionPowers
import OSR.Toolkit.SubstitutionValues

@[expose] public section

/-! # Rubi section 4.1.12: substitutions with integer powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_12Rule081LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule081LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.conditions rubi04_01_12Rule081LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.body rubi04_01_12Rule081LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.result rubi04_01_12Rule081LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.integrals rubi04_01_12Rule081LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_12Rule081LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨n0, hJ⟩ : n ≠ 0 ∧ ∃ k : ℤ, 1 * n⁻¹ = k := by tauto
  have f0 : f ≠ 0 := by tauto
  clear hc
  refine ⟨1 * (n * f)⁻¹, .of_forall fun x hF => ?_⟩
  have hn : P.powDefined (e + f * x) n := by tauto
  have u0 := L.pow.ne_zero _ _ hn
  have y0 := L.alg.ne_zero _ _ hn
  have hy : P.powDefined (P.pow (e + f * x) n) (1 * n⁻¹) := by
    obtain ⟨J, hJ⟩ := hJ
    rw [hJ]
    exact L.pow.int_defined _ J y0
  have hy1 : P.powDefined (P.pow (e + f * x) n) (1 * n⁻¹ + -1) := by simpa using L.pow.shift_defined _ _ (-1) hy
  obtain ⟨z0, z1⟩ := L.pow_zero_exponent u0
  have e1 : P.pow (P.pow (e + f * x) n) (1 * n⁻¹) = e + f * x := by
    have := (L.pow_pow_mul_pow_of_integer_exponent (e := 1) hJ hn z0 (by field_simp; ring)).2
    rw [(L.pow_one_exponent u0).2, z1, mul_one] at this
    exact this.symm
  have e2 : P.pow (P.pow (e + f * x) n) (1 * n⁻¹ + -1) = (e + f * x) * (P.pow (e + f * x) n)⁻¹ := by
    have := L.pow.pow_add_int (P.pow (e + f * x) n) (1 * n⁻¹) (-1) y0
    rw [e1] at this
    simpa using this
  have dn : P.powDefined (e + f * x) (n + -1) := by simpa using L.pow.shift_defined _ _ (-1) hn
  have e3 : P.pow (e + f * x) (n + -1) = P.pow (e + f * x) n * (e + f * x)⁻¹ := by
    simpa using L.pow.pow_add_int (e + f * x) n (-1) u0
  have e4 : g + -1 * e * h * f⁻¹ + h * (e + f * x) * f⁻¹ = g + h * x := by field_simp; ring
  rw [e1, e2, e4, e3]
  refine ⟨hn, ⟨hF.2.2, ⟨n0, hy1⟩, ⟨f0, ⟨n0, hy⟩, f0⟩, hF.1⟩, mul_ne_zero n0 f0, rfl, ?_, ?_⟩
  · field_simp
  · exact mul_ne_zero (mul_ne_zero n0 (mul_ne_zero y0 (inv_ne_zero u0))) f0

theorem rubi04_01_12Rule082LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule082LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.conditions rubi04_01_12Rule082LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.body rubi04_01_12Rule082LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.result rubi04_01_12Rule082LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.integrals rubi04_01_12Rule082LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_12Rule082LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨n0, hJ⟩ : n ≠ 0 ∧ ∃ k : ℤ, 1 * n⁻¹ = k := by tauto
  have f0 : f ≠ 0 := by tauto
  clear hc
  refine ⟨1 * (n * f)⁻¹, .of_forall fun x hF => ?_⟩
  have hn : P.powDefined (e + f * x) n := by tauto
  have u0 := L.pow.ne_zero _ _ hn
  have y0 := L.alg.ne_zero _ _ hn
  have hy : P.powDefined (P.pow (e + f * x) n) (1 * n⁻¹) := by
    obtain ⟨J, hJ⟩ := hJ
    rw [hJ]
    exact L.pow.int_defined _ J y0
  have hy1 : P.powDefined (P.pow (e + f * x) n) (1 * n⁻¹ + -1) := by simpa using L.pow.shift_defined _ _ (-1) hy
  obtain ⟨z0, z1⟩ := L.pow_zero_exponent u0
  have e1 : P.pow (P.pow (e + f * x) n) (1 * n⁻¹) = e + f * x := by
    have := (L.pow_pow_mul_pow_of_integer_exponent (e := 1) hJ hn z0 (by field_simp; ring)).2
    rw [(L.pow_one_exponent u0).2, z1, mul_one] at this
    exact this.symm
  have e2 : P.pow (P.pow (e + f * x) n) (1 * n⁻¹ + -1) = (e + f * x) * (P.pow (e + f * x) n)⁻¹ := by
    have := L.pow.pow_add_int (P.pow (e + f * x) n) (1 * n⁻¹) (-1) y0
    rw [e1] at this
    simpa using this
  have dn : P.powDefined (e + f * x) (n + -1) := by simpa using L.pow.shift_defined _ _ (-1) hn
  have e3 : P.pow (e + f * x) (n + -1) = P.pow (e + f * x) n * (e + f * x)⁻¹ := by
    simpa using L.pow.pow_add_int (e + f * x) n (-1) u0
  have e4 : g + -1 * e * h * f⁻¹ + h * (e + f * x) * f⁻¹ = g + h * x := by field_simp; ring
  rw [e1, e2, e4, e3]
  refine ⟨hn, ⟨hF.2.2, ⟨n0, hy1⟩, ⟨f0, ⟨n0, hy⟩, f0⟩, hF.1⟩, mul_ne_zero n0 f0, rfl, ?_, ?_⟩
  · field_simp
  · exact mul_ne_zero (mul_ne_zero n0 (mul_ne_zero y0 (inv_ne_zero u0))) f0

theorem rubi04_01_12Rule081LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_12Rule081LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution .real := rubi04_01_12Rule081LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_01_12Rule081LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_12Rule081LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule081LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

theorem rubi04_01_12Rule082LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_12Rule082LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution .real := rubi04_01_12Rule082LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_01_12Rule082LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_12Rule082LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule082LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
