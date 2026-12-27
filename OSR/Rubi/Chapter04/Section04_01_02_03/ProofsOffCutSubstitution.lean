module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedOffCutSubstitution
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.1.2.3: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  obtain ⟨j0, hj0⟩ : ∃ j : ℤ, m + -1 * 2⁻¹ = ↑j := by assumption
  obtain rfl : m = (↑j0 + 2⁻¹) := by linear_combination hj0
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (g * I.sin (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.sin (e + f * x)) ((↑j0 + 2⁻¹)) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (a + -1 * b * I.sin (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + -1 * b * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have zp1 := L.pow_half _ zn1
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j0) (2⁻¹) h2 h2 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have dr0 : I.rootDefined (a + b * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 d0 (by norm_num)
  have ds0 := L.root_sq _ dr0
  have dn0 := L.root_ne_zero dr0 n2
  have dp0 := L.pow_half _ n2
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have x2 : a + b * I.sin (e + f * x) ≠ 0 := by first | assumption | exact c0 | exact s0 | grind | (intro h0; simp [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq, h0] at *; done) | (intro h0; simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at *; grind)
  have b0 : a + b * I.sin (e + f * x) = (a + b * I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 x2; grind) | grind)
  have N0 : a + b * I.sin (e + f * x) ≠ 0 := by rw [b0]; exact zpow_ne_zero _ x2
  have y0_2 : ((a + b * I.sin (e + f * x)) ^ (1 : ℤ)) ^ (j0 : ℤ) = ((a + b * I.sin (e + f * x)) ^ j0) ^ (1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have b1 : a + b * I.sin (e + f * x) = (a + b * I.sin (e + f * x)) ^ (1 : ℤ) := by
    first
      | (simp only [zpow_one]; done)
      | (simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
         try field_simp
         first | done | (clear * - q0 rel0 p1 p2 x2; grind) | grind)
  have N1 : a + b * I.sin (e + f * x) ≠ 0 := by rw [b1]; exact zpow_ne_zero _ x2
  have y1_2 : ((a + b * I.sin (e + f * x)) ^ (1 : ℤ)) ^ ((-j0) : ℤ) = ((a + b * I.sin (e + f * x)) ^ j0) ^ (-1 : ℤ) := by
    simp only [← zpow_mul, ← zpow_add₀ x2]
    first | done | (congr 1; ring)
  have K1 : (a + b * I.sin (e + f * x)) ^ ((-j0) : ℤ) = (((a + b * I.sin (e + f * x)) ^ j0) ^ (-1 : ℤ)) :=
    Eq.trans (congrArg (fun w => w ^ ((-j0) : ℤ)) b1) (by
      simp only [mul_zpow, one_zpow, y1_2])
  have i0 : P.powDefined (a + b * I.sin (e + f * x)) ((↑j0 + 2⁻¹) + -1 * 2⁻¹) := by
    have := L.pow.int_defined (a + b * I.sin (e + f * x)) (j0) (by first | exact N0 | assumption | (simp [*]; done) | (simp [*, L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; done) | grind)
    rwa [show (((j0 : ℤ)) : 𝕜) = (↑j0 + 2⁻¹) + -1 * 2⁻¹ by push_cast; ring] at this
  have fi0 := L.alg.ne_zero _ _ i0
  have k0 : P.pow (a + b * I.sin (e + f * x)) ((↑j0 + 2⁻¹) + -1 * 2⁻¹) = (a + b * I.sin (e + f * x)) ^ (j0 : ℤ) := by
    rw [show ((↑j0 + 2⁻¹) + -1 * 2⁻¹ : 𝕜) = ((j0 : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_int]
  have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 rel0 n1 n2 n3 zn1; grind)
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [(dp0.symm).trans e0]
     try simp only [k0]
     try simp only [zp1, dp0]
     try simp only [K1]
     have hX0 := zpow_ne_zero j0 x2
     generalize (a + b * I.sin (e + f * x)) ^ j0 = X0 at *
     generalize P.pow (g * I.sin (e + f * x)) (p) = Q0 at *
     generalize P.pow (a + b * I.sin (e + f * x)) ((↑j0 + 2⁻¹)) = Q1 at *
     generalize P.pow (c + d * I.sin (e + f * x)) (n) = Q2 at *
     generalize hB3 : a + -1 * b * I.sin (e + f * x) = B3 at *
     generalize hB1 : a + b * I.sin (e + f * x) = B1 at *
     generalize hB2 : c + d * I.sin (e + f * x) = B2 at *
     generalize hB0 : g * I.sin (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, ds0]
     field_simp
     try simp only [zs1, ds0]
     first
       | done
       | ring1
       | (clear * - q0 rel0 cc0 cs0 cz0 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 rel0 p1 p2 cc0 cs0 cz0 hB0 hB1 hB2 hB3 zs1 ds0 n1 n2 n3 zn1; grind))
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

theorem rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts.body rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts]))

end OSR.Rubi
