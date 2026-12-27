module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedOffCutSubstitution
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.VariesTrigonometricSquares

@[expose] public section

/-! # Rubi section 4.1.7: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  generalize I.ext.fn "k" [(m + -1) * P.pow 2 (-1)] = K at *
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (c * I.cos (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (d * I.sin (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) ((m + -1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-2 * j - 1) (2 * ((m + -1) * 2⁻¹ + -1 * ↑j)) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) ((m + -1) * 2⁻¹ + -1 * ↑j) z1 z1 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have hb0 : d * I.ext.fn "ff" [e, f] * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) = d * I.sin (e + f * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb2 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬c = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : c ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : c = (c) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x1 x3; grind) | grind)
  have N0 : c ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x3
  have y0_3 : ((c) ^ (1 : ℤ)) ^ ((2 * j + 1) : ℤ) = ((c) ^ j) ^ (2 : ℤ) * (c) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K0 : (c) ^ ((2 * j + 1) : ℤ) = (((c) ^ j) ^ (2 : ℤ) * (c) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_3])
  have b1 : c * I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) * (c) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x1 x3; grind) | grind)
  have N1 : c * I.cos (e + f * x) ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x1) (zpow_ne_zero _ x3)
  have y1_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((-2 * j - 1) : ℤ) = ((I.cos (e + f * x)) ^ j) ^ (-2 : ℤ) * (I.cos (e + f * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have y1_3 : ((c) ^ (1 : ℤ)) ^ ((-2 * j - 1) : ℤ) = ((c) ^ j) ^ (-2 : ℤ) * (c) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K1 : (c * I.cos (e + f * x)) ^ ((-2 * j - 1) : ℤ) = (((I.cos (e + f * x)) ^ j) ^ (-2 : ℤ) * (I.cos (e + f * x)) ^ (-1 : ℤ)) * (((c) ^ j) ^ (-2 : ℤ) * (c) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-2 * j - 1) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_1, y1_3])
  have b2 : I.cos (e + f * x) ^ 2 = (I.cos (e + f * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x1 x3; grind) | grind)
  have N2 : I.cos (e + f * x) ^ 2 ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x1
  have y2_1 : ((I.cos (e + f * x)) ^ (2 : ℤ)) ^ ((-j) : ℤ) = ((I.cos (e + f * x)) ^ j) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K2 : (I.cos (e + f * x) ^ 2) ^ ((-j) : ℤ) = (((I.cos (e + f * x)) ^ j) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-j) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_1])
  have i0 : P.powDefined (c) (2 * ↑j + 1) := by
    have := L.pow.int_defined (c) ((2 * j + 1)) (by first | exact N0 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j + 1) : ℤ)) : 𝕜) = 2 * ↑j + 1 by push_cast; ring] at this
  have fi0 := L.alg.ne_zero _ _ i0
  have k0 : P.pow (c) (2 * ↑j + 1) = (c) ^ ((2 * j + 1) : ℤ) := by
    rw [show (2 * ↑j + 1 : 𝕜) = (((2 * j + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : c ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cc1 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
  have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have cs1 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp only [h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  have gz1 := L.alg.ne_zero _ _ z1
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1, hb2]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [k0]
     try simp only [K0, K1, K2]
     have hX0 := zpow_ne_zero j x1
     generalize (I.cos (e + f * x)) ^ j = X0 at *
     have hX1 := zpow_ne_zero j x3
     generalize (c) ^ j = X1 at *
     generalize P.pow (c * I.cos (e + f * x)) (m) = Q0 at *
     generalize P.pow (d * I.sin (e + f * x)) (n) = Q1 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q2 at *
     generalize P.pow (I.cos (e + f * x) ^ 2) ((m + -1) * 2⁻¹) = Q3 at *
     generalize hB2 : a + b * I.sin (e + f * x) ^ 2 = B2 at *
     generalize hB0 : c * I.cos (e + f * x) = B0 at *
     generalize hB1 : d * I.sin (e + f * x) = B1 at *
     generalize hB3 : I.cos (e + f * x) ^ 2 = B3 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     first
       | done
       | ring1
       | (clear * - q0 cc0 cc1 cs0 cs1 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 p0 p1 cc0 cc1 cs0 cs1 hB0 hB1 hB2 hB3 n1 n2 n3 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [k0]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]))

end OSR.Rubi
