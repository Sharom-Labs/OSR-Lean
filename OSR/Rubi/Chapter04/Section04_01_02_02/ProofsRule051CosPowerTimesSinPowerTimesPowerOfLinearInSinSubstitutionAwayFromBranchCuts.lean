module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedOffCutSubstitution
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.1.2.2: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, p * 2⁻¹ = ↑j := by assumption
  obtain rfl : p = (2 * ↑j0) := by linear_combination 2 * hj0
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (I.cos (e + f * x)) ((2 * ↑j0)) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have k0 : P.pow (I.cos (e + f * x)) ((2 * ↑j0)) = (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) := by
    rw [show ((2 * ↑j0) : 𝕜) = (((2 * j0) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have h2 : P.powDefined (d * I.sin (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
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
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (j0 - 1) (m + (2 * ↑j0) * 2⁻¹ + -1 * 2⁻¹) h3 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (j0 - 1) ((2 * ↑j0) * 2⁻¹ + -1 * 2⁻¹) z2 z2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬a = 0 := by first | assumption | grind
  have p3 : ¬b = 0 := by first | assumption | grind
  have x1 : I.cos (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x2 : a + b * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x3 : a + -1 * b * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x4 : a ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have x5 : b ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : I.cos (e + f * x) = (I.cos (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 p3 x1 x2 x3 x4 x5; grind) | grind)
  have N0 : I.cos (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x1
  have y0_1 : ((I.cos (e + f * x)) ^ (1 : ℤ)) ^ ((2 * j0) : ℤ) = ((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x1]
    first | done | (congr 1; ring)
  have K0 : (I.cos (e + f * x)) ^ ((2 * j0) : ℤ) = (((I.cos (e + f * x)) ^ j0) ^ (2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0) : ℤ)) b0) (by
      simp only [mul_zpow, one_zpow, y0_1])
  have b1 : a = (a) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 p3 x1 x2 x3 x4 x5; grind) | grind)
  have N1 : a ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x4
  have y1_4 : ((a) ^ (1 : ℤ)) ^ ((2 * j0 - 2) : ℤ) = ((a) ^ j0) ^ (2 : ℤ) * (a) ^ (-2 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x4]
    first | done | (congr 1; ring)
  have K1 : (a) ^ ((2 * j0 - 2) : ℤ) = (((a) ^ j0) ^ (2 : ℤ) * (a) ^ (-2 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((2 * j0 - 2) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_4])
  have b2 : a + b * I.sin (e + f * x) = (a + b * I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 p3 x1 x2 x3 x4 x5; grind) | grind)
  have N2 : a + b * I.sin (e + f * x) ≠ 0 := by rw [b2]; exact zpow_ne_zero _ x2
  have y2_2 : ((a + b * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 - 1) : ℤ) = ((a + b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K2 : (a + b * I.sin (e + f * x)) ^ ((j0 - 1) : ℤ) = (((a + b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b2) (by
      simp only [mul_zpow, one_zpow, y2_2])
  have b3 : a + -1 * b * I.sin (e + f * x) = (a + -1 * b * I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 p3 x1 x2 x3 x4 x5; grind) | grind)
  have N3 : a + -1 * b * I.sin (e + f * x) ≠ 0 := by rw [b3]; exact zpow_ne_zero _ x3
  have y3_3 : ((a + -1 * b * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((j0 - 1) : ℤ) = ((a + -1 * b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (a + -1 * b * I.sin (e + f * x)) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x3]
    first | done | (congr 1; ring)
  have K3 : (a + -1 * b * I.sin (e + f * x)) ^ ((j0 - 1) : ℤ) = (((a + -1 * b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) * (a + -1 * b * I.sin (e + f * x)) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((j0 - 1) : ℤ)) b3) (by
      simp only [mul_zpow, one_zpow, y3_3])
  have pr0 : (I.cos (e + f * x)) ^ 2 * (b) ^ 2 = (a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)) := by
    first | (clear * - q0 rel0 p1 p2 p3; grind) | grind
  have relp0j0 : ((I.cos (e + f * x)) ^ j0) ^ 2 * ((b) ^ j0) ^ 2 = (a + b * I.sin (e + f * x)) ^ j0 * (a + -1 * b * I.sin (e + f * x)) ^ j0 := by
    have h := congrArg (fun w => w ^ j0) pr0
    have a1 : ((I.cos (e + f * x)) ^ 2) ^ j0 = ((I.cos (e + f * x)) ^ j0) ^ 2 := by
      rw [← zpow_natCast ((I.cos (e + f * x)) ^ j0), ← zpow_natCast (I.cos (e + f * x)), ← zpow_mul, ← zpow_mul, mul_comm j0]
    have a5 : ((b) ^ 2) ^ j0 = ((b) ^ j0) ^ 2 := by
      rw [← zpow_natCast ((b) ^ j0), ← zpow_natCast (b), ← zpow_mul, ← zpow_mul, mul_comm j0]
    simpa only [mul_zpow, one_zpow, a1, a5] using h
  have relj0a : (a ^ j0) ^ 2 = (b ^ j0) ^ 2 := by
    have h0 : a ^ 2 = b ^ 2 := by grind
    rw [← zpow_natCast (a ^ j0), ← zpow_natCast (b ^ j0), ← zpow_mul, ← zpow_mul, mul_comm, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, h0]
  have i1 : P.powDefined (a) ((2 * ↑j0) + -1 * 2) := by
    have := L.pow.int_defined (a) ((2 * j0 - 2)) (by first | exact N1 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show ((((2 * j0 - 2) : ℤ)) : 𝕜) = (2 * ↑j0) + -1 * 2 by push_cast; ring] at this
  have fi1 := L.alg.ne_zero _ _ i1
  have k1 : P.pow (a) ((2 * ↑j0) + -1 * 2) = (a) ^ ((2 * j0 - 2) : ℤ) := by
    rw [show ((2 * ↑j0) + -1 * 2 : 𝕜) = (((2 * j0 - 2) : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp only [h, zero_mul, mul_zero])
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [k0, k1]
     try simp only [zp1, zp2]
     try simp only [K0, K1, K2, K3]
     have hX0 := zpow_ne_zero j0 x1
     generalize (I.cos (e + f * x)) ^ j0 = X0 at *
     have hX1 := zpow_ne_zero j0 x2
     generalize (a + b * I.sin (e + f * x)) ^ j0 = X1 at *
     have hX2 := zpow_ne_zero j0 x3
     generalize (a + -1 * b * I.sin (e + f * x)) ^ j0 = X2 at *
     have hX3 := zpow_ne_zero j0 x4
     generalize (a) ^ j0 = X3 at *
     have hX4 := zpow_ne_zero j0 x5
     generalize (b) ^ j0 = X4 at *
     generalize P.pow (d * I.sin (e + f * x)) (n) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q1 at *
     generalize hB3 : a + -1 * b * I.sin (e + f * x) = B3 at *
     generalize hB2 : a + b * I.sin (e + f * x) = B2 at *
     generalize hB1 : d * I.sin (e + f * x) = B1 at *
     generalize hB0 : I.cos (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - q0 rel0 relp0j0 relj0a cc0 cs0 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 rel0 p1 p2 p3 relp0j0 relj0a cc0 cs0 hB0 hB1 hB2 hB3 zs1 zs2 n1 n2 n3 zn2; grind))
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

theorem rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.body rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_02Rule051CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts]))

end OSR.Rubi
