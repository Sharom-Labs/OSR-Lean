module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedCorrectedFactors
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.1.7: corrected substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected.conditions rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected.body rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected.result
      rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected.integrals rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : n = (2 * ↑j0 + 1) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (c * I.cos (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (I.sin (e + f * x)) ((2 * ↑j0 + 1)) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have k0 : P.pow (I.sin (e + f * x)) ((2 * ↑j0 + 1)) = (I.sin (e + f * x)) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h3 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have hb0 : c * I.ext.fn "ff" [e, f] * (I.cos (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) = c * I.cos (e + f * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.cos (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = 1 + -1 * I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb2 : a + b + -1 * b * I.ext.fn "ff" [e, f] ^ 2 * (I.cos (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬f = 0 := by first | assumption | grind
  have x0 : I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.sin (e + f * x) = (I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0; grind) | grind)
  have N0 : I.sin (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x0
  have y0_0 : ((I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = (I.sin (e + f * x)) ^ (1 : ℤ) * ((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K0 : (I.sin (e + f * x)) ^ ((2 * j0 + 1) : ℤ) = ((I.sin (e + f * x)) ^ (1 : ℤ) * ((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_0])
  have b1 : 1 + -1 * I.cos (e + f * x) ^ 2 = (I.sin (e + f * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0; grind) | grind)
  have N1 : 1 + -1 * I.cos (e + f * x) ^ 2 ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x0
  have y1_0 : ((I.sin (e + f * x)) ^ (2 : ℤ)) ^ (j0 : ℤ) = ((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K1 : (1 + -1 * I.cos (e + f * x) ^ 2) ^ (j0 : ℤ) = (((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_0])
  have i1 : P.powDefined (1 + -1 * I.cos (e + f * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) := by
    have := L.pow.int_defined (1 + -1 * I.cos (e + f * x) ^ 2) (j0) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j0 : ℤ)) : 𝕜) = ((2 * ↑j0 + 1) + -1) * 2⁻¹ by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (1 + -1 * I.cos (e + f * x) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) = (1 + -1 * I.cos (e + f * x) ^ 2) ^ (j0 : ℤ) := by
    rw [show (((2 * ↑j0 + 1) + -1) * 2⁻¹ : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : c ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh3 := L.alg.ne_zero _ _ h3
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1, hb2]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k0, k1]
     try simp only [K0, K1]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (e + f * x)) ^ j0 = X0 at *
     generalize P.pow (c * I.cos (e + f * x)) (m) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q1 at *
     generalize hB2 : a + b * I.sin (e + f * x) ^ 2 = B2 at *
     generalize hB0 : c * I.cos (e + f * x) = B0 at *
     generalize hB1 : I.sin (e + f * x) = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     first
       | done
       | ring1
       | (clear * - q0 cc0 cs0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 p0 cc0 cs0 hB0 hB1 hB2 n1 n2 n3; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected.heads rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected.heads], fun E _ => rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected.heads rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected.heads], fun E _ => rubi04_01_07Rule031TwoSinPowersTimesPowerOfQuadraticBinomialInSinSubstitutionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
