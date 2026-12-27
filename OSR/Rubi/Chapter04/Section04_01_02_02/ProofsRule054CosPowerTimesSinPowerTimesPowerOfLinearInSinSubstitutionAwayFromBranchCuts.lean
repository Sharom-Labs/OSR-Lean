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

theorem rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (g * I.cos (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (d * I.sin (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (a + b * I.sin (e + f * x)) ((p + -1) * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  have z2 : P.powDefined (a + -1 * b * I.sin (e + f * x)) ((p + -1) * 2⁻¹) := by assumption
  have zn2 := L.pow.ne_zero _ _ z2
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (p + -1) h1 h1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 0 (m + (p + -1) * 2⁻¹) h3 z1 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cc1 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
  have cs0 : I.cos (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have cs1 : I.sin (e + f * x) ≠ 0 := fun h => n2 (by simp only [h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  have gz1 := L.alg.ne_zero _ _ z1
  have gz2 := L.alg.ne_zero _ _ z2
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     generalize P.pow (g * I.cos (e + f * x)) (p) = Q0 at *
     generalize P.pow (d * I.sin (e + f * x)) (n) = Q1 at *
     generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q2 at *
     generalize P.pow (a + b * I.sin (e + f * x)) ((p + -1) * 2⁻¹) = Q3 at *
     generalize P.pow (a + -1 * b * I.sin (e + f * x)) ((p + -1) * 2⁻¹) = Q4 at *
     generalize hB3 : a + -1 * b * I.sin (e + f * x) = B3 at *
     generalize hB2 : a + b * I.sin (e + f * x) = B2 at *
     generalize hB0 : g * I.cos (e + f * x) = B0 at *
     generalize hB1 : d * I.sin (e + f * x) = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     first
       | done
       | ring1
       | (clear * - q0 rel0 cc0 cc1 cs0 cs1 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 rel0 p1 p2 cc0 cc1 cs0 cs1 hB0 hB1 hB2 hB3 n1 n2 n3 zn2; grind))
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

theorem rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.body rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_02Rule054CosPowerTimesSinPowerTimesPowerOfLinearInSinSubstitutionAwayFromBranchCuts]))

end OSR.Rubi
