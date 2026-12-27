module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section

/-! # Rubi section 4.1.5: substitution rules, for ℝ and ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) : SubstitutionHoldsForAllExponents I P "x" rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution.conditions rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution.body rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution.result
      rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution.integrals rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ _ (by rfl) (by rfl)
    (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution] at hc hF ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, (n + -1) * 2⁻¹ = ↑j := by assumption
  obtain rfl : n = (2 * ↑j0 + 1) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (c + d * x)
  have h1 : P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ((2 * ↑j0 + 1)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ((2 * ↑j0 + 1)) = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0 + 1) : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have p0 : ¬a ^ 2 + b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬a = 0 := by first | assumption | grind
  have p2 : ¬d = 0 := by first | assumption | grind
  have p3 : ¬b = 0 := by first | assumption | grind
  have x2 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : a * I.cos (c + d * x) + b * I.sin (c + d * x) = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 p2 p3 x2; grind) | grind)
  have N0 : a * I.cos (c + d * x) + b * I.sin (c + d * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x2
  have y0_2 : ((a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = ((a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ j0) ^ (2 : ℤ) * (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K0 : (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ ((2 * j0 + 1) : ℤ) = (((a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ j0) ^ (2 : ℤ) * (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_2])
  have b1 : a ^ 2 + b ^ 2 + -1 * (b * I.cos (c + d * x) + -1 * a * I.sin (c + d * x)) ^ 2 = (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 p2 p3 x2; grind) | grind)
  have N1 : a ^ 2 + b ^ 2 + -1 * (b * I.cos (c + d * x) + -1 * a * I.sin (c + d * x)) ^ 2 ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x2
  have y1_2 : ((a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ (2 : ℤ)) ^ (j0 : ℤ) = ((a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K1 : (a ^ 2 + b ^ 2 + -1 * (b * I.cos (c + d * x) + -1 * a * I.sin (c + d * x)) ^ 2) ^ (j0 : ℤ) = (((a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_2])
  have i1 : P.powDefined (a ^ 2 + b ^ 2 + -1 * (b * I.cos (c + d * x) + -1 * a * I.sin (c + d * x)) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) := by
    have := L.pow.int_defined (a ^ 2 + b ^ 2 + -1 * (b * I.cos (c + d * x) + -1 * a * I.sin (c + d * x)) ^ 2) (j0) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j0 : ℤ)) : 𝕜) = ((2 * ↑j0 + 1) + -1) * 2⁻¹ by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (a ^ 2 + b ^ 2 + -1 * (b * I.cos (c + d * x) + -1 * a * I.sin (c + d * x)) ^ 2) (((2 * ↑j0 + 1) + -1) * 2⁻¹) = (a ^ 2 + b ^ 2 + -1 * (b * I.cos (c + d * x) + -1 * a * I.sin (c + d * x)) ^ 2) ^ (j0 : ℤ) := by
    rw [show (((2 * ↑j0 + 1) + -1) * 2⁻¹ : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k0, k1]
     try simp only [K0, K1]
     have hX0 := zpow_ne_zero j0 x2
     generalize (a * I.cos (c + d * x) + b * I.sin (c + d * x)) ^ j0 = X0 at *
     generalize hB0 : a * I.cos (c + d * x) + b * I.sin (c + d * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     first
       | done
       | ring1
       | (clear * - q0 hB0; grind)
       | grind
       | (clear * - q0 p0 p1 p2 p3 hB0 n1; grind))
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

theorem rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution .real := rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution_holds_of_laws InterpretationLaws.real nonzeroDerivativeMapsAreOpen_real

theorem rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_05Rule002PowerOfLinearInCosAndSinSubstitution_holds_of_laws InterpretationLaws.complex nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
