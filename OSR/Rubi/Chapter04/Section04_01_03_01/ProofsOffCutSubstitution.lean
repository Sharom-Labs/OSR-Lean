module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedOffCutSubstitution
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.1.3.1: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts.result
      rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts.integrals rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (a + b * I.sin (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (c + d * I.sin (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (A + B * I.sin (e + f * x)) (p) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (a + b * I.sin (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + b * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have zp1 := L.pow_half _ zn1
  have z2 : P.powDefined (c + d * I.sin (e + f * x)) 2⁻¹ := by assumption
  have zr2 : I.rootDefined (c + d * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have zn2 := L.pow.ne_zero _ _ z2
  have zs2 := L.root_sq _ zr2
  have ze2 := L.root_ne_zero zr2 zn2
  have zp2 := L.pow_half _ zn2
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (-1) (m + -1 * 2⁻¹) h1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (-1) (n + -1 * 2⁻¹) h2 z2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have rel0 : b * c + a * d = 0 := by first | assumption | grind
  have rel1 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have p3 : ¬f = 0 := by first | assumption | grind
  have p4 : ¬d = 0 := by first | assumption | grind
  have cz0 : I.cos (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 rel0 rel1 n1 n2 n3; grind)
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [zp1, zp2]
     generalize P.pow (a + b * I.sin (e + f * x)) (m) = Q0 at *
     generalize P.pow (c + d * I.sin (e + f * x)) (n) = Q1 at *
     generalize P.pow (A + B * I.sin (e + f * x)) (p) = Q2 at *
     generalize hB0 : a + b * I.sin (e + f * x) = B0 at *
     generalize hB1 : c + d * I.sin (e + f * x) = B1 at *
     generalize hB2 : A + B * I.sin (e + f * x) = B2 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - q0 rel0 rel1 cz0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 rel0 rel1 p2 p3 p4 cz0 hB0 hB1 hB2 zs1 zs2 n1 n2 n3; grind))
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

theorem rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts.conditions rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts.body rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v => by
        slope_values [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts.heads rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts.heads]) rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_03_01Rule045ThreePowersOfLinearInSinSubstitutionAwayFromBranchCuts]))

theorem rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts.conditions rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts.conditions F' rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts.result
      rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts.integrals rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "A" = A, env "B" = B, env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have h1 : P.powDefined (a + b * I.cos (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (c + d * I.cos (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (A + B * I.cos (e + f * x)) (p) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (a + b * I.cos (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + b * I.cos (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have zp1 := L.pow_half _ zn1
  have z2 : P.powDefined (c + d * I.cos (e + f * x)) 2⁻¹ := by assumption
  have zr2 : I.rootDefined (c + d * I.cos (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have zn2 := L.pow.ne_zero _ _ z2
  have zs2 := L.root_sq _ zr2
  have ze2 := L.root_ne_zero zr2 zn2
  have zp2 := L.pow_half _ zn2
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (-1) (m + -1 * 2⁻¹) h1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (-1) (n + -1 * 2⁻¹) h2 z2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have rel0 : b * c + a * d = 0 := by first | assumption | grind
  have rel1 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have p3 : ¬f = 0 := by first | assumption | grind
  have p4 : ¬d = 0 := by first | assumption | grind
  have cz0 : I.sin (e + f * x) ≠ 0 := by first | assumption | (intro h0; clear * - h0 q0 rel0 rel1 n1 n2 n3; grind)
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [zp1, zp2]
     generalize P.pow (a + b * I.cos (e + f * x)) (m) = Q0 at *
     generalize P.pow (c + d * I.cos (e + f * x)) (n) = Q1 at *
     generalize P.pow (A + B * I.cos (e + f * x)) (p) = Q2 at *
     generalize hB0 : a + b * I.cos (e + f * x) = B0 at *
     generalize hB1 : c + d * I.cos (e + f * x) = B1 at *
     generalize hB2 : A + B * I.cos (e + f * x) = B2 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - q0 rel0 rel1 cz0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - q0 rel0 rel1 p2 p3 p4 cz0 hB0 hB1 hB2 zs1 zs2 n1 n2 n3; grind))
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

theorem rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts.conditions rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts.body rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v => by
        slope_values [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts.heads rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts.heads]) rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_03_01Rule046ThreePowersOfLinearInCosSubstitutionAwayFromBranchCuts]))

end OSR.Rubi
