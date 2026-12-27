module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedOffCutSubstitution
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.5.1.2: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.conditions rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.conditions F' rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.result
      rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.integrals rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have hr1 : I.rootDefined (a + b * I.fn .csc (e + f * x)) 2 := by assumption
  have n1 : a + b * I.fn .csc (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by assumption : P.powDefined (a + b * I.fn .csc (e + f * x)) 2⁻¹)
  have rs1 := L.root_sq _ hr1
  have rn1 := L.root_ne_zero hr1 n1
  have h1 := L.root_pow _ 2⁻¹ hr1 n1
  have rp1 := L.pow_half _ n1
  have h2 : P.powDefined (d * I.fn .csc (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (a + -1 * b * I.fn .csc (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (a + -1 * b * I.fn .csc (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have zp1 := L.pow_half _ zn1
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (n + -1) h2 h2 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have u0 : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]; field_simp; grind
  have v0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have w0 : 1 + I.fn .cot (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬b = 0 := by first | assumption | grind
  have p2 : ¬f = 0 := by first | assumption | grind
  have cc0 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try simp only [rp1, zp1]
     generalize P.pow (d * I.fn .csc (e + f * x)) (n) = Q0 at *
     generalize hB2 : a + -1 * b * I.fn .csc (e + f * x) = B2 at *
     generalize hB0 : a + b * I.fn .csc (e + f * x) = B0 at *
     generalize hB1 : d * I.fn .csc (e + f * x) = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, rs1, zs1]
     field_simp
     try simp only [rs1, zs1]
     first
       | done
       | ring1
       | (clear * - u0 rel0 cc0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - u0 v0 w0 rel0 p1 p2 cc0 hB0 hB1 hB2 rs1 zs1 n1 n2 zn1; grind))
  all_goals try first
    | assumption
    | trivial
    | (refine Eq.trans ?_ (Eq.refl _); skip; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | (refine Eq.trans ?_ (Eq.refl _); skip; try rw [e0]; try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_zpow, inv_zpow]; try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; first | done | ring1 | grind)
    | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne]
  all_goals try first
    | exact .inl (by simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; grind)
    | exact .inr (.inl (by simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]; field_simp; grind))
    | exact .inr (.inl (by grind))

theorem rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.conditions rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.body rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.heads rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.heads]) rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_02Rule020SqrtOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts]))

theorem rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.conditions rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.conditions F' rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.result
      rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.integrals rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have h1 : P.powDefined (a + b * I.fn .csc (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (d * I.fn .csc (e + f * x)) (n) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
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
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 1 (-1) (m + -1 * 2⁻¹) h1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (n + -1) h2 h2 (by push_cast; ring)
  have f1 := L.alg.ne_zero _ _ d1
  have u0 : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]; field_simp; grind
  have v0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have w0 : 1 + I.fn .cot (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have rel0 : a ^ 2 + -1 * b ^ 2 = 0 := by first | assumption | grind
  have p1 : ¬b = 0 := by first | assumption | grind
  have p2 : ¬f = 0 := by first | assumption | grind
  have cc0 : d ≠ 0 := fun h => n2 (by rw [h, zero_mul])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     try rw [e1]
     try simp only [zp1, zp2]
     generalize P.pow (a + b * I.fn .csc (e + f * x)) (m) = Q0 at *
     generalize P.pow (d * I.fn .csc (e + f * x)) (n) = Q1 at *
     generalize hB2 : a + -1 * b * I.fn .csc (e + f * x) = B2 at *
     generalize hB0 : a + b * I.fn .csc (e + f * x) = B0 at *
     generalize hB1 : d * I.fn .csc (e + f * x) = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - u0 rel0 cc0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - u0 v0 w0 rel0 p1 p2 cc0 hB0 hB1 hB2 zs1 zs2 n1 n2 zn2; grind))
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

theorem rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.conditions rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.body rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
        slope_values [rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.heads rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts.heads]) rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_02Rule041PowerOfLinearInCscTimesCscPowerSubstitutionAwayFromBranchCuts]))

theorem rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts.conditions rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts.body F'
      [((.app2 .add (.int 1) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.pow (.int 2) (.int (-1)))), ((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts.conditions F' rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts.result
      rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts.integrals rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have s0 : I.sin (e + f * x) ≠ 0 := L.fn.csc_ne _ (by assumption : I.fnDefined .csc (e + f * x))
  have Dcsc0 := FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ s0) rfl
  have Dcot0 := FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ s0) rfl
  have h1 : P.powDefined (a + b * I.fn .csc (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have z1 : P.powDefined (1 + I.fn .csc (e + f * x)) 2⁻¹ := by assumption
  have zr1 : I.rootDefined (1 + I.fn .csc (e + f * x)) 2 := L.root_of_half _ _ 1 z1 (by norm_num)
  have zn1 := L.pow.ne_zero _ _ z1
  have zs1 := L.root_sq _ zr1
  have ze1 := L.root_ne_zero zr1 zn1
  have zp1 := L.pow_half _ zn1
  have z2 : P.powDefined (1 + -1 * I.fn .csc (e + f * x)) 2⁻¹ := by assumption
  have zr2 : I.rootDefined (1 + -1 * I.fn .csc (e + f * x)) 2 := L.root_of_half _ _ 1 z2 (by norm_num)
  have zn2 := L.pow.ne_zero _ _ z2
  have zs2 := L.root_sq _ zr2
  have ze2 := L.root_ne_zero zr2 zn2
  have zp2 := L.pow_half _ zn2
  have u0 : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]; field_simp; grind
  have v0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have w0 : 1 + I.fn .cot (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have p0 : ¬f = 0 := by first | assumption | grind
  have gh1 := L.alg.ne_zero _ _ h1
  all_goals try constructorm* _ ∧ _
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try simp only [zp1, zp2]
     generalize P.pow (a + b * I.fn .csc (e + f * x)) (m) = Q0 at *
     generalize hB2 : 1 + -1 * I.fn .csc (e + f * x) = B2 at *
     generalize hB0 : a + b * I.fn .csc (e + f * x) = B0 at *
     generalize hB1 : 1 + I.fn .csc (e + f * x) = B1 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow, zs1, zs2]
     field_simp
     try simp only [zs1, zs2]
     first
       | done
       | ring1
       | (clear * - u0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - u0 v0 w0 p0 hB0 hB1 hB2 zs1 zs2 n1 zn1 zn2; grind))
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

theorem rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts.conditions rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts.body rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      ((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_add (1)).congr fun v => by
        slope_values [rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := -1) (by grind)).const_add (1)).congr fun v => by
        slope_values [rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts.heads rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts.heads]) rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_02Rule049CscTimesPowerOfLinearInCscSubstitutionAwayFromBranchCuts]))

end OSR.Rubi
