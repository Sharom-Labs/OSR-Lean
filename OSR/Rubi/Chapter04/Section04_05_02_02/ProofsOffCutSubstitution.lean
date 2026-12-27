module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedOffCutSubstitution
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.5.2.2: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.conditions rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.conditions F' rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.result
      rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.integrals rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have h1 : P.powDefined (a + b * I.fn .csc (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (c + d * I.fn .csc (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (a + b * I.fn .csc (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have zp1 := L.pow_half _ zn1
  have z2 : P.powDefined (c + d * I.fn .csc (e + f * x)) 2⁻¹ := by assumption
  have zr2 : I.rootDefined (c + d * I.fn .csc (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have zn2 := L.pow.ne_zero _ _ z2
  have zs2 := L.root_sq _ zr2
  have ze2 := L.root_ne_zero zr2 zn2
  have zp2 := L.pow_half _ zn2
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (-1) (m + -1 * 2⁻¹) h1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (-1) (n + -1 * 2⁻¹) h2 z2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have u0 : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]; field_simp; grind
  have v0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have w0 : 1 + I.fn .cot (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have rel0 : b * c + a * d = 0 := by first | assumption | grind
  have rel1 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p2 : ¬f = 0 := by first | assumption | grind
  have p3 : ¬b = 0 := by first | assumption | grind
  have p4 : ¬d = 0 := by first | assumption | grind
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [zp1, zp2]
     generalize P.pow (a + b * I.fn .csc (e + f * x)) (m) = Q0 at *
     generalize P.pow (c + d * I.fn .csc (e + f * x)) (n) = Q1 at *
     generalize hB0 : a + b * I.fn .csc (e + f * x) = B0 at *
     generalize hB1 : c + d * I.fn .csc (e + f * x) = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - u0 rel0 rel1 hB0 hB1; grind)
       | grind
       | (clear * - u0 v0 w0 rel0 rel1 p2 p3 p4 hB0 hB1 zs1 zs2 n1 n2; grind))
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

theorem rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.conditions rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.body rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v => by
        slope_values [rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.heads rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.heads]) rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_02_02Rule012CscTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts]))

theorem rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.conditions rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.conditions F' rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.result
      rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.integrals rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have h1 : P.powDefined (g * I.fn .csc (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.fn .csc (e + f * x)) (m) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (c + d * I.fn .csc (e + f * x)) (n) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (a + b * I.fn .csc (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have zp1 := L.pow_half _ zn1
  have z2 : P.powDefined (c + d * I.fn .csc (e + f * x)) 2⁻¹ := by assumption
  have zr2 : I.rootDefined (c + d * I.fn .csc (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have zn2 := L.pow.ne_zero _ _ z2
  have zs2 := L.root_sq _ zr2
  have ze2 := L.root_ne_zero zr2 zn2
  have zp2 := L.pow_half _ zn2
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (-1) (m + -1 * 2⁻¹) h2 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (-1) (n + -1 * 2⁻¹) h3 z2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  obtain ⟨d2, e2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (p + -1) h1 h1 (by push_cast; ring)
  have f2 := L.alg.ne_zero _ _ d2
  have u0 : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]; field_simp; grind
  have v0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have w0 : 1 + I.fn .cot (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have rel0 : b * c + a * d = 0 := by first | assumption | grind
  have rel1 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p2 : ¬f = 0 := by first | assumption | grind
  have p3 : ¬b = 0 := by first | assumption | grind
  have p4 : ¬d = 0 := by first | assumption | grind
  have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try rw [e2]
     try simp only [zp1, zp2]
     generalize P.pow (g * I.fn .csc (e + f * x)) (p) = Q0 at *
     generalize P.pow (a + b * I.fn .csc (e + f * x)) (m) = Q1 at *
     generalize P.pow (c + d * I.fn .csc (e + f * x)) (n) = Q2 at *
     generalize hB1 : a + b * I.fn .csc (e + f * x) = B1 at *
     generalize hB2 : c + d * I.fn .csc (e + f * x) = B2 at *
     generalize hB0 : g * I.fn .csc (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - u0 rel0 rel1 cc0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - u0 v0 w0 rel0 rel1 p2 p3 p4 cc0 hB0 hB1 hB2 zs1 zs2 n1 n2 n3; grind))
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

theorem rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.conditions rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.body rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v => by
        slope_values [rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.heads rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.heads]) rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_02_02Rule015CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts]))

theorem rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.conditions rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.conditions F' rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.result
      rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.integrals rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have h1 : P.powDefined (g * I.fn .csc (e + f * x)) (p) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.fn .csc (e + f * x)) (m) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have h3 : P.powDefined (c + d * I.fn .csc (e + f * x)) (n) := by assumption
  have n3 := L.pow.ne_zero _ _ h3
  have z1 : P.powDefined (a + b * I.fn .csc (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have zp1 := L.pow_half _ zn1
  have z2 : P.powDefined (a + -1 * b * I.fn .csc (e + f * x)) 2⁻¹ := by assumption
  have zr2 : I.rootDefined (a + -1 * b * I.fn .csc (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have zn2 := L.pow.ne_zero _ _ z2
  have zs2 := L.root_sq _ zr2
  have ze2 := L.root_ne_zero zr2 zn2
  have zp2 := L.pow_half _ zn2
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (-1) (m + -1 * 2⁻¹) h2 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (p + -1) h1 h1 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have u0 : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]; field_simp; grind
  have v0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have w0 : 1 + I.fn .cot (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬f = 0 := by first | assumption | grind
  have p2 : ¬b = 0 := by first | assumption | grind
  have cc0 : g ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gh3 := L.alg.ne_zero _ _ h3
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [zp1, zp2]
     generalize P.pow (g * I.fn .csc (e + f * x)) (p) = Q0 at *
     generalize P.pow (a + b * I.fn .csc (e + f * x)) (m) = Q1 at *
     generalize P.pow (c + d * I.fn .csc (e + f * x)) (n) = Q2 at *
     generalize hB3 : a + -1 * b * I.fn .csc (e + f * x) = B3 at *
     generalize hB1 : a + b * I.fn .csc (e + f * x) = B1 at *
     generalize hB2 : c + d * I.fn .csc (e + f * x) = B2 at *
     generalize hB0 : g * I.fn .csc (e + f * x) = B0 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - u0 rel0 cc0 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - u0 v0 w0 rel0 p1 p2 cc0 hB0 hB1 hB2 hB3 zs1 zs2 n1 n2 n3 zn2; grind))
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

theorem rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.conditions rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.body rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.heads rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.heads]) rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_02_02Rule038CscPowerTimesTwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts]))

end OSR.Rubi
