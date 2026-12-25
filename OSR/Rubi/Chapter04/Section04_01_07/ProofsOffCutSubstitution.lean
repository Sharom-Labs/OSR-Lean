module

public import OSR.Rubi.Chapter04.Section04_01_07.StatedOffCutSubstitution
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.VariesTrigonometricSquares

@[expose] public section

/-! # Rubi section 4.1.7: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (I.cos (e + f * x) ^ 2) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have zp1 := L.pow_half _ zn1
  have hb0 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬f = 0 := by first | assumption | grind
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 n1 zn1; grind)
  have gh1 := L.alg.ne_zero _ _ h1
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [zp1]
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q0 at *
     generalize hB0 : a + b * I.sin (e + f * x) ^ 2 = B0 at *
     generalize hB1 : I.cos (e + f * x) ^ 2 = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1]
     field_simp
     try simp only [zs1]
     first
       | done
       | ring1
       | (clear * - q0 cz0 hB0 hB1; grind)
       | grind
       | (clear * - q0 p0 cz0 hB0 hB1 zs1 n1 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]))

theorem rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (I.sin (e + f * x)) ((2 * ↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.sin (e + f * x)) ((2 * ↑j0)) = (I.sin (e + f * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (I.cos (e + f * x) ^ 2) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have zp1 := L.pow_half _ zn1
  have hb0 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬f = 0 := by first | assumption | grind
  have x0 : I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : I.ext.fn "ff" [e, f] ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.sin (e + f * x) = (I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x3; grind) | grind)
  have N0 : I.sin (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x0
  have y0_0 : ((I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K0 : (I.sin (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_0])
  have b1 : I.ext.fn "ff" [e, f] = (I.ext.fn "ff" [e, f]) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x3; grind) | grind)
  have N1 : I.ext.fn "ff" [e, f] ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x3
  have y1_3 : ((I.ext.fn "ff" [e, f]) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = ((I.ext.fn "ff" [e, f]) ^ j0) ^ (2 : ℤ) * (I.ext.fn "ff" [e, f]) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K1 : (I.ext.fn "ff" [e, f]) ^ ((2 * j0 + 1) : ℤ) = (((I.ext.fn "ff" [e, f]) ^ j0) ^ (2 : ℤ) * (I.ext.fn "ff" [e, f]) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_3])
  have b2 : I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹ = (I.sin (e + f * x)) ^ (1 : ℤ) * (I.ext.fn "ff" [e, f]) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x0 x3; grind) | grind)
  have N2 : I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹ ≠ 0 := by rw [b2]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x3)
  have y2_0 : ((I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y2_3 : ((I.ext.fn "ff" [e, f]) ^ (-1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.ext.fn "ff" [e, f]) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K2 : (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ ((2 * j0) : ℤ) = (((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ)) * (((I.ext.fn "ff" [e, f]) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_0, y2_3])
  have i1 : P.powDefined (I.ext.fn "ff" [e, f]) ((2 * ↑j0) + 1) := by
    have := L.pow.int_defined (I.ext.fn "ff" [e, f]) ((2 * j0 + 1)) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + 1) : ℤ)) : 𝕜) = (2 * ↑j0) + 1 by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (I.ext.fn "ff" [e, f]) ((2 * ↑j0) + 1) = (I.ext.fn "ff" [e, f]) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0) + 1 : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have i2 : P.powDefined (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ((2 * ↑j0)) := by
    have := L.pow.int_defined (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ((2 * j0)) (by first | exact N2 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0) : ℤ)) : 𝕜) = (2 * ↑j0) by push_cast; ring] at this
  have fi2 := L.alg.ne_zero _ _ i2
  have k2 : P.pow (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ((2 * ↑j0)) = (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 n1 n2 zn1; grind)
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [k0, k1, k2]
     try simp only [zp1]
     try simp only [K0, K1, K2]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (e + f * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x3
     generalize (I.ext.fn "ff" [e, f]) ^ j0 = X1 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q0 at *
     generalize hB1 : a + b * I.sin (e + f * x) ^ 2 = B1 at *
     generalize hB2 : I.cos (e + f * x) ^ 2 = B2 at *
     generalize hB0 : I.sin (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1]
     field_simp
     try simp only [zs1]
     first
       | done
       | ring1
       | (clear * - q0 cz0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 p0 cz0 hB0 hB1 hB2 zs1 n1 n2 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [k0, k1, k2]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]))

theorem rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body F'
      [((.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  generalize I.ext.fn "k" [(m + -1) * P.pow 2 (-1)] = K at *
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (d * I.sin (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (I.sin (e + f * x) ^ 2) ((m + -1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-2 * j - 1) (2 * ((m + -1) * 2⁻¹ + -1 * ↑j)) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) ((m + -1) * 2⁻¹ + -1 * ↑j) z1 z1 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have hb0 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.cos (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : a + b + -1 * b * I.ext.fn "ff" [e, f] ^ 2 * (I.cos (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬d = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have x0 : I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : d ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : d = (d) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x0 x3; grind) | grind)
  have N0 : d ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x3
  have y0_3 : ((d) ^ (1 : ℤ)) ^ ((2 * j + 1) : ℤ) = ((d) ^ j) ^ (2 : ℤ) * (d) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K0 : (d) ^ ((2 * j + 1) : ℤ) = (((d) ^ j) ^ (2 : ℤ) * (d) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_3])
  have b1 : d * I.sin (e + f * x) = (I.sin (e + f * x)) ^ (1 : ℤ) * (d) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x0 x3; grind) | grind)
  have N1 : d * I.sin (e + f * x) ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x3)
  have y1_0 : ((I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((-2 * j - 1) : ℤ) = ((I.sin (e + f * x)) ^ j) ^ (-2 : ℤ) * (I.sin (e + f * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y1_3 : ((d) ^ (1 : ℤ)) ^ ((-2 * j - 1) : ℤ) = ((d) ^ j) ^ (-2 : ℤ) * (d) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K1 : (d * I.sin (e + f * x)) ^ ((-2 * j - 1) : ℤ) = (((I.sin (e + f * x)) ^ j) ^ (-2 : ℤ) * (I.sin (e + f * x)) ^ (-1 : ℤ)) * (((d) ^ j) ^ (-2 : ℤ) * (d) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-2 * j - 1) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_0, y1_3])
  have b2 : I.sin (e + f * x) ^ 2 = (I.sin (e + f * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x0 x3; grind) | grind)
  have N2 : I.sin (e + f * x) ^ 2 ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x0
  have y2_0 : ((I.sin (e + f * x)) ^ (2 : ℤ)) ^ ((-j) : ℤ) = ((I.sin (e + f * x)) ^ j) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have K2 : (I.sin (e + f * x) ^ 2) ^ ((-j) : ℤ) = (((I.sin (e + f * x)) ^ j) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-j) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_0])
  have i0 : P.powDefined (d) (2 * ↑j + 1) := by
    have := L.pow.int_defined (d) ((2 * j + 1)) (by first | exact N0 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j + 1) : ℤ)) : 𝕜) = 2 * ↑j + 1 by push_cast; ring] at this
  have fi0 := L.alg.ne_zero _ _ i0
  have k0 : P.pow (d) (2 * ↑j + 1) = (d) ^ ((2 * j + 1) : ℤ) := by
    rw [show (2 * ↑j + 1 : 𝕜) = (((2 * j + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : d ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gz1 := L.alg.ne_zero _ _ z1
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [k0]
     try simp only [K0, K1, K2]
     have hX0 := zpow_ne_zero j x0
     generalize (I.sin (e + f * x)) ^ j = X0 at *
     have hX1 := zpow_ne_zero j x3
     generalize (d) ^ j = X1 at *
     generalize P.pow (d * I.sin (e + f * x)) (m) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q1 at *
     generalize P.pow (I.sin (e + f * x) ^ 2) ((m + -1) * 2⁻¹) = Q2 at *
     generalize hB1 : a + b * I.sin (e + f * x) ^ 2 = B1 at *
     generalize hB0 : d * I.sin (e + f * x) = B0 at *
     generalize hB2 : I.sin (e + f * x) ^ 2 = B2 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     first
       | done
       | ring1
       | (clear * - q0 cc0 cs0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 p0 p1 cc0 cs0 hB0 hB1 hB2 n1 n2 zn1; grind))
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

theorem rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_sine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule021SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]))

theorem rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (I.cos (e + f * x)) ((2 * ↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.cos (e + f * x)) ((2 * ↑j0)) = (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (I.cos (e + f * x) ^ 2) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have zp1 := L.pow_half _ zn1
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (j0 - 1) (((2 * ↑j0) + -1) * 2⁻¹) z1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have hb0 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬f = 0 := by first | assumption | grind
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x1; grind) | grind)
  have N0 : I.cos (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
  have y0_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_1])
  have b1 : I.cos (e + f * x) ^ 2 = (I.cos (e + f * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x1; grind) | grind)
  have N1 : I.cos (e + f * x) ^ 2 ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x1
  have y1_1 : ((I.cos (e + f * x)) ^ (2 : ℤ)) ^ ((j0 - 1) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) * (I.cos (e + f * x)) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K1 : (I.cos (e + f * x) ^ 2) ^ ((j0 - 1) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) * (I.cos (e + f * x)) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_1])
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 n1 n2 zn1; grind)
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try simp only [k0]
     try simp only [zp1]
     try simp only [K0, K1]
     have hX0 := zpow_ne_zero j0 x1
     generalize (I.cos (e + f * x)) ^ j0 = X0 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q0 at *
     generalize hB1 : a + b * I.sin (e + f * x) ^ 2 = B1 at *
     generalize hB2 : I.cos (e + f * x) ^ 2 = B2 at *
     generalize hB0 : I.cos (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1]
     field_simp
     try simp only [zs1]
     first
       | done
       | ring1
       | (clear * - q0 cz0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 p0 cz0 hB0 hB1 hB2 zs1 n1 n2 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0]; try simp only [k0]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]))

theorem rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  generalize I.ext.fn "k" [(m + -1) * P.pow 2 (-1)] = K at *
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, K = ↑j := by assumption
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (d * I.cos (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) ((m + -1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-2 * j - 1) (2 * ((m + -1) * 2⁻¹ + -1 * ↑j)) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) ((m + -1) * 2⁻¹ + -1 * ↑j) z1 z1 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have hb0 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬d = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : d ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : d = (d) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x1 x3; grind) | grind)
  have N0 : d ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x3
  have y0_3 : ((d) ^ (1 : ℤ)) ^ ((2 * j + 1) : ℤ) = ((d) ^ j) ^ (2 : ℤ) * (d) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K0 : (d) ^ ((2 * j + 1) : ℤ) = (((d) ^ j) ^ (2 : ℤ) * (d) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j + 1) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_3])
  have b1 : d * I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) * (d) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 p1 x1 x3; grind) | grind)
  have N1 : d * I.cos (e + f * x) ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x1) (zpow_ne_zero _ x3)
  have y1_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((-2 * j - 1) : ℤ) = ((I.cos (e + f * x)) ^ j) ^ (-2 : ℤ) * (I.cos (e + f * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have y1_3 : ((d) ^ (1 : ℤ)) ^ ((-2 * j - 1) : ℤ) = ((d) ^ j) ^ (-2 : ℤ) * (d) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K1 : (d * I.cos (e + f * x)) ^ ((-2 * j - 1) : ℤ) = (((I.cos (e + f * x)) ^ j) ^ (-2 : ℤ) * (I.cos (e + f * x)) ^ (-1 : ℤ)) * (((d) ^ j) ^ (-2 : ℤ) * (d) ^ (-1 : ℤ)) :=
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
  have i0 : P.powDefined (d) (2 * ↑j + 1) := by
    have := L.pow.int_defined (d) ((2 * j + 1)) (by first | exact N0 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j + 1) : ℤ)) : 𝕜) = 2 * ↑j + 1 by push_cast; ring] at this
  have fi0 := L.alg.ne_zero _ _ i0
  have k0 : P.pow (d) (2 * ↑j + 1) = (d) ^ ((2 * j + 1) : ℤ) := by
    rw [show (2 * ↑j + 1 : 𝕜) = (((2 * j + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : d ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gz1 := L.alg.ne_zero _ _ z1
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [k0]
     try simp only [K0, K1, K2]
     have hX0 := zpow_ne_zero j x1
     generalize (I.cos (e + f * x)) ^ j = X0 at *
     have hX1 := zpow_ne_zero j x3
     generalize (d) ^ j = X1 at *
     generalize P.pow (d * I.cos (e + f * x)) (m) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q1 at *
     generalize P.pow (I.cos (e + f * x) ^ 2) ((m + -1) * 2⁻¹) = Q2 at *
     generalize hB1 : a + b * I.sin (e + f * x) ^ 2 = B1 at *
     generalize hB0 : d * I.cos (e + f * x) = B0 at *
     generalize hB2 : I.cos (e + f * x) ^ 2 = B2 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     first
       | done
       | ring1
       | (clear * - q0 cc0 cs0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 p0 p1 cc0 cs0 hB0 hB1 hB2 n1 n2 zn1; grind))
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

theorem rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule025CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]))

theorem rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have h1 : P.powDefined (I.tan (e + f * x)) ((2 * ↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.tan (e + f * x)) ((2 * ↑j0)) = (I.tan (e + f * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by rw [L.fn.tan_eq, h, zero_mul])
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (I.cos (e + f * x) ^ 2) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have zp1 := L.pow_half _ zn1
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 j0 (((2 * ↑j0) + 1) * 2⁻¹) z1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have hb0 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.sin (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + -1 * I.ext.fn "ff" [e, f] ^ 2 * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.cos (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬f = 0 := by first | assumption | grind
  have x0 : I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : I.ext.fn "ff" [e, f] ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.tan (e + f * x) = (I.sin (e + f * x)) ^ (1 : ℤ) * (I.cos (e + f * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N0 : I.tan (e + f * x) ≠ 0 := by rw [b0]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x1)
  have y0_0 : ((I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y0_1 : ((I.cos (e + f * x)) ^ (-1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.tan (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ)) * (((I.cos (e + f * x)) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_0, y0_1])
  have b1 : I.ext.fn "ff" [e, f] = (I.ext.fn "ff" [e, f]) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N1 : I.ext.fn "ff" [e, f] ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x3
  have y1_3 : ((I.ext.fn "ff" [e, f]) ^ (1 : ℤ)) ^ ((2 * j0 + 1) : ℤ) = ((I.ext.fn "ff" [e, f]) ^ j0) ^ (2 : ℤ) * (I.ext.fn "ff" [e, f]) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K1 : (I.ext.fn "ff" [e, f]) ^ ((2 * j0 + 1) : ℤ) = (((I.ext.fn "ff" [e, f]) ^ j0) ^ (2 : ℤ) * (I.ext.fn "ff" [e, f]) ^ (1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 + 1) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_3])
  have b2 : I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹ = (I.sin (e + f * x)) ^ (1 : ℤ) * (I.ext.fn "ff" [e, f]) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N2 : I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹ ≠ 0 := by rw [b2]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x3)
  have y2_0 : ((I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y2_3 : ((I.ext.fn "ff" [e, f]) ^ (-1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.ext.fn "ff" [e, f]) ^ j0) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K2 : (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ ((2 * j0) : ℤ) = (((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ)) * (((I.ext.fn "ff" [e, f]) ^ j0) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_0, y2_3])
  have b3 : I.cos (e + f * x) ^ 2 = (I.cos (e + f * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 p0 x0 x1 x3; grind) | grind)
  have N3 : I.cos (e + f * x) ^ 2 ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x1
  have y3_1 : ((I.cos (e + f * x)) ^ (2 : ℤ)) ^ (j0 : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K3 : (I.cos (e + f * x) ^ 2) ^ (j0 : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ (j0 : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_1])
  have i1 : P.powDefined (I.ext.fn "ff" [e, f]) ((2 * ↑j0) + 1) := by
    have := L.pow.int_defined (I.ext.fn "ff" [e, f]) ((2 * j0 + 1)) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 + 1) : ℤ)) : 𝕜) = (2 * ↑j0) + 1 by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (I.ext.fn "ff" [e, f]) ((2 * ↑j0) + 1) = (I.ext.fn "ff" [e, f]) ^ ((2 * j0 + 1) : ℤ) := by
    rw [show ((2 * ↑j0) + 1 : 𝕜) = (((2 * j0 + 1) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have i2 : P.powDefined (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ((2 * ↑j0)) := by
    have := L.pow.int_defined (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ((2 * j0)) (by first | exact N2 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0) : ℤ)) : 𝕜) = (2 * ↑j0) by push_cast; ring] at this
  have fi2 := L.alg.ne_zero _ _ i2
  have k2 : P.pow (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ((2 * ↑j0)) = (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp only [L.fn.tan_eq, h, zero_mul, mul_zero])
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 n1 n2 zn1; grind)
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try simp only [k0, k1, k2]
     try simp only [zp1]
     try simp only [K0, K1, K2, K3]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (e + f * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x1
     generalize (I.cos (e + f * x)) ^ j0 = X1 at *
     have hX2 := zpow_ne_zero j0 x3
     generalize (I.ext.fn "ff" [e, f]) ^ j0 = X2 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q0 at *
     generalize hB1 : a + b * I.sin (e + f * x) ^ 2 = B1 at *
     generalize hB2 : I.cos (e + f * x) ^ 2 = B2 at *
     generalize hB0 : I.tan (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1]
     try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1 hB2
     field_simp
     try field_simp at hB0
     try field_simp at hB1
     try field_simp at hB2
     try simp only [zs1]
     first
       | done
       | ring1
       | (clear * - q0 cs0 cz0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 c0 s0 p0 cs0 cz0 hB0 hB1 hB2 zs1 n1 n2 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0]; try simp only [k0, k1, k2]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]))

theorem rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))), ((.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "m"))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have h1 : P.powDefined (d * I.tan (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) ((m + 1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  have z2 : P.powDefined (I.sin (e + f * x)) (m) := by assumption
  have zn2 := L.pow.ne_zero _ _ z2
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 1 (m + 1) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 1 (m + 1) z2 z2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have hb0 : I.ext.fn "ff" [e, f] * (I.sin (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) = I.sin (e + f * x) := by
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
  have p0 : ¬f = 0 := by first | assumption | grind
  have cc0 : d ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp only [L.fn.tan_eq, h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gz1 := L.alg.ne_zero _ _ z1
  have gz2 := L.alg.ne_zero _ _ z2
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1, hb2]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     generalize P.pow (d * I.tan (e + f * x)) (m) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q1 at *
     generalize P.pow (I.cos (e + f * x) ^ 2) ((m + 1) * 2⁻¹) = Q2 at *
     generalize P.pow (I.sin (e + f * x)) (m) = Q3 at *
     generalize hB1 : a + b * I.sin (e + f * x) ^ 2 = B1 at *
     generalize hB0 : d * I.tan (e + f * x) = B0 at *
     generalize hB2 : I.cos (e + f * x) ^ 2 = B2 at *
     generalize hB3 : I.sin (e + f * x) = B3 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1 hB2 hB3
     field_simp
     try field_simp at hB0
     try field_simp at hB1
     try field_simp at hB2
     try field_simp at hB3
     first
       | done
       | ring1
       | (clear * - q0 cc0 cs0 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 c0 p0 cc0 cs0 hB0 hB1 hB2 hB3 n1 n2 zn1 zn2; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
        slope_values [rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
        slope_values [rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule029TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]))

theorem rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body F'
      [((.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (2 * ↑j0) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (I.cos (e + f * x)) ((2 * ↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.cos (e + f * x)) ((2 * ↑j0)) = (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (d * I.sin (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (a + b * I.sin (e + f * x) ^ 2) (p) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (I.cos (e + f * x) ^ 2) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (I.cos (e + f * x) ^ 2) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have zp1 := L.pow_half _ zn1
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (j0 - 1) (((2 * ↑j0) + -1) * 2⁻¹) z1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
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
  have p0 : ¬f = 0 := by first | assumption | grind
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x1; grind) | grind)
  have N0 : I.cos (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
  have y0_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_1])
  have b1 : I.cos (e + f * x) ^ 2 = (I.cos (e + f * x)) ^ (2 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 p0 x1; grind) | grind)
  have N1 : I.cos (e + f * x) ^ 2 ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x1
  have y1_1 : ((I.cos (e + f * x)) ^ (2 : ℤ)) ^ ((j0 - 1) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) * (I.cos (e + f * x)) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K1 : (I.cos (e + f * x) ^ 2) ^ ((j0 - 1) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) * (I.cos (e + f * x)) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_1])
  have cc0 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp only [h, zero_mul, mul_zero])
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 n1 n2 n3 zn1; grind)
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1, hb2]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try simp only [k0]
     try simp only [zp1]
     try simp only [K0, K1]
     have hX0 := zpow_ne_zero j0 x1
     generalize (I.cos (e + f * x)) ^ j0 = X0 at *
     generalize P.pow (d * I.sin (e + f * x)) (n) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x) ^ 2) (p) = Q1 at *
     generalize hB2 : a + b * I.sin (e + f * x) ^ 2 = B2 at *
     generalize hB1 : d * I.sin (e + f * x) = B1 at *
     generalize hB3 : I.cos (e + f * x) ^ 2 = B3 at *
     generalize hB0 : I.cos (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1]
     field_simp
     try simp only [zs1]
     first
       | done
       | ring1
       | (clear * - q0 cc0 cs0 cz0 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 p0 cc0 cs0 cz0 hB0 hB1 hB2 hB3 zs1 n1 n2 n3 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0]; try simp only [k0]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_cosine_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).congr fun v => by
      slope_values [rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule033CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]))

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
theorem rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule034CosPowerTimesSinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]))

end OSR.Rubi
