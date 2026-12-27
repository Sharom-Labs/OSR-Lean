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
theorem rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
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
theorem rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts]))

end OSR.Rubi
