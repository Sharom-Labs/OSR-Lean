module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedOffCutSubstitution
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.1.1.3: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, p * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = (2 * ↑j0) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have h1 : P.powDefined (I.tan (e + f * x)) ((2 * ↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.tan (e + f * x)) ((2 * ↑j0)) = (I.tan (e + f * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have s0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by rw [L.fn.tan_eq, h, zero_mul])
  have z1 : P.powDefined (a + b * I.sin (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + b * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have zp1 := L.pow_half _ zn1
  have z2 : P.powDefined (a + -1 * b * I.sin (e + f * x)) 2⁻¹ := by assumption
  have zr2 : I.rootDefined (a + -1 * b * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have zn2 := L.pow.ne_zero _ _ z2
  have zs2 := L.root_sq _ zr2
  have ze2 := L.root_ne_zero zr2 zn2
  have zp2 := L.pow_half _ zn2
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (-j0 - 1) (m + -1 * ((2 * ↑j0) + 1) * 2⁻¹) h2 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 j0 (((2 * ↑j0) + 1) * 2⁻¹) z2 z2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have hb0 : a + -1 * (b * I.sin (e + f * x)) = a + -1 * b * I.sin (e + f * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have x0 : I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x2 : a + b * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : a + -1 * b * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x5 : b ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.tan (e + f * x) = (I.sin (e + f * x)) ^ (1 : ℤ) * (I.cos (e + f * x)) ^ (-1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 rel0 p1 p2 x0 x1 x2 x3 x5; grind) | grind)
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
  have b1 : b * I.sin (e + f * x) = (I.sin (e + f * x)) ^ (1 : ℤ) * (b) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 rel0 p1 p2 x0 x1 x2 x3 x5; grind) | grind)
  have N1 : b * I.sin (e + f * x) ≠ 0 := by rw [b1]; exact mul_ne_zero (zpow_ne_zero _ x0) (zpow_ne_zero _ x5)
  have y1_0 : ((I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x0]
    first | done | (congr 1; ring)
  have y1_5 : ((b) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((b) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x5]
    first | done | (congr 1; ring)
  have K1 : (b * I.sin (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.sin (e + f * x)) ^ j0) ^ (2 : ℤ)) * (((b) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_0, y1_5])
  have b2 : a + b * I.sin (e + f * x) = (a + b * I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 rel0 p1 p2 x0 x1 x2 x3 x5; grind) | grind)
  have N2 : a + b * I.sin (e + f * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x2
  have y2_2 : ((a + b * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((-j0 - 1) : ℤ) = ((a + b * I.sin (e + f * x)) ^ j0) ^ (-1 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K2 : (a + b * I.sin (e + f * x)) ^ ((-j0 - 1) : ℤ) = (((a + b * I.sin (e + f * x)) ^ j0) ^ (-1 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-j0 - 1) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_2])
  have b3 : a + -1 * b * I.sin (e + f * x) = (a + -1 * b * I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 c0 s0 rel0 p1 p2 x0 x1 x2 x3 x5; grind) | grind)
  have N3 : a + -1 * b * I.sin (e + f * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x3
  have y3_3 : ((a + -1 * b * I.sin (e + f * x)) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((a + -1 * b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have pr0 : (I.cos (e + f * x)) ^ 2 * (b) ^ 2 = (a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)) := by
    first | (clear * - q0 c0 s0 rel0 p1 p2; grind) | grind
  have relp0j0 : ((I.cos (e + f * x)) ^ j0) ^ 2 * ((b) ^ j0) ^ 2 = (a + b * I.sin (e + f * x)) ^ j0 * (a + -1 * b * I.sin (e + f * x)) ^ j0 := by
    have h := congrArg (fun w => w ^ j0) pr0
    have a1 : ((I.cos (e + f * x)) ^ 2) ^ j0 = ((I.cos (e + f * x)) ^ j0) ^ 2 := by
      rw [← zpow_natCast ((I.cos (e + f * x)) ^ j0), ← zpow_natCast (I.cos (e + f * x)), ← zpow_mul, ← zpow_mul, mul_comm j0]
    have a5 : ((b) ^ 2) ^ j0 = ((b) ^ j0) ^ 2 := by
      rw [← zpow_natCast ((b) ^ j0), ← zpow_natCast (b), ← zpow_mul, ← zpow_mul, mul_comm j0]
    simpa only [mul_zpow, one_zpow, a1, a5] using h
  have i1 : P.powDefined (b * I.sin (e + f * x)) ((2 * ↑j0)) := by
    have := L.pow.int_defined (b * I.sin (e + f * x)) ((2 * j0)) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0) : ℤ)) : 𝕜) = (2 * ↑j0) by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (b * I.sin (e + f * x)) ((2 * ↑j0)) = (b * I.sin (e + f * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp only [L.fn.tan_eq, h, zero_mul, mul_zero])
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 rel0 relp0j0 n1 n2 zn2; grind)
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [k0, k1]
     try simp only [zp1, zp2]
     try simp only [K0, K1, K2]
     have hX0 := zpow_ne_zero j0 x0
     generalize (I.sin (e + f * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x1
     generalize (I.cos (e + f * x)) ^ j0 = X1 at *
     have hX2 := zpow_ne_zero j0 x2
     generalize (a + b * I.sin (e + f * x)) ^ j0 = X2 at *
     have hX3 := zpow_ne_zero j0 x3
     generalize (a + -1 * b * I.sin (e + f * x)) ^ j0 = X3 at *
     have hX4 := zpow_ne_zero j0 x5
     generalize (b) ^ j0 = X4 at *
     generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q0 at *
     generalize hB2 : a + -1 * b * I.sin (e + f * x) = B2 at *
     generalize hB1 : a + b * I.sin (e + f * x) = B1 at *
     generalize hB0 : I.tan (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at ⊢ hB0 hB1 hB2
     field_simp
     try field_simp at hB0
     try field_simp at hB1
     try field_simp at hB2
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - q0 rel0 relp0j0 cs0 cz0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 c0 s0 rel0 p1 p2 relp0j0 cs0 cz0 hB0 hB1 hB2 zs1 zs2 n1 n2 zn2; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1]; try simp only [k0, k1]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.body rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_01_03Rule014TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts]))

theorem rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1))))), ((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.pow (.int 2) (.int (-1))))), ((.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "p"))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have h1 : P.powDefined (g * I.tan (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (a + -1 * b * I.sin (e + f * x)) ((p + 1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  have z2 : P.powDefined (a + b * I.sin (e + f * x)) ((p + 1) * 2⁻¹) := by assumption
  have zn2 := L.pow.ne_zero _ _ z2
  have z3 : P.powDefined (b * I.sin (e + f * x)) (p) := by assumption
  have zn3 := L.pow.ne_zero _ _ z3
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 1 (p + 1) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (m + -1 * (p + 1) * 2⁻¹) h2 z2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  obtain ⟨d2, e2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 1 (p + 1) z3 z3 (by push_cast; ring)
  have f2 := L.alg.ne_zero _ _ d2
  have hb0 : a + -1 * (b * I.sin (e + f * x)) = a + -1 * b * I.sin (e + f * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cc1 : b ≠ 0 := fun h => zn3 (by rw [h, zero_mul])
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp only [L.fn.tan_eq, h, zero_mul, mul_zero])
  have cs1 : I.sin (e + f * x) ≠ 0 := fun h => zn3 (by simp only [h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gz2 := L.alg.ne_zero _ _ z2
  have gz1 := L.alg.ne_zero _ _ z1
  have gz3 := L.alg.ne_zero _ _ z3
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try rw [e2]
     generalize P.pow (g * I.tan (e + f * x)) (p) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q1 at *
     generalize P.pow (a + b * I.sin (e + f * x)) ((p + 1) * 2⁻¹) = Q2 at *
     generalize P.pow (a + -1 * b * I.sin (e + f * x)) ((p + 1) * 2⁻¹) = Q3 at *
     generalize P.pow (b * I.sin (e + f * x)) (p) = Q4 at *
     generalize hB2 : a + -1 * b * I.sin (e + f * x) = B2 at *
     generalize hB1 : a + b * I.sin (e + f * x) = B1 at *
     generalize hB0 : g * I.tan (e + f * x) = B0 at *
     generalize hB3 : b * I.sin (e + f * x) = B3 at *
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
       | (clear * - q0 rel0 cc0 cc1 cs0 cs1 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 c0 rel0 p1 p2 cc0 cc1 cs0 cs1 hB0 hB1 hB2 hB3 n1 n2 zn1 zn3; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0, e1, e2]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.body rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).congr fun v => by
        slope_values [rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_01_03Rule015TanPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts]))

end OSR.Rubi
