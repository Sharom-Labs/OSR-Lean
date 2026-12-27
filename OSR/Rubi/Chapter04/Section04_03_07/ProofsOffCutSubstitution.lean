module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_07.StatedOffCutSubstitution
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.VariesTrigonometricSquares

@[expose] public section

/-! # Rubi section 4.3.7: substitution rules over ℂ, off the branch cuts of the new bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.conditions rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.body F'
      [((.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))), ((.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.var "m"))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.conditions F' rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.result
      rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.integrals rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.tan_ne _ (by assumption : I.tanDefined (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have h1 : P.powDefined (d * I.sin (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.tan (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (I.fn .sec (e + f * x) ^ 2) (m * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  have z2 : P.powDefined (I.tan (e + f * x)) (m) := by assumption
  have zn2 := L.pow.ne_zero _ _ z2
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 1 (m * 2⁻¹ + 1) z1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have hb0 : I.ext.fn "ff" [e, f] * (I.tan (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) = I.tan (e + f * x) := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : 1 + I.ext.fn "ff" [e, f] ^ 2 * (I.tan (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.fn .sec (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb2 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.tan (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.tan (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have p0 : ¬f = 0 := by first | assumption | grind
  have cc0 : d ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have cs0 : I.sin (e + f * x) ≠ 0 := fun h => n1 (by simp only [h, zero_mul, mul_zero])
  have cs1 : I.sin (e + f * x) ≠ 0 := fun h => zn2 (by simp only [L.fn.tan_eq, h, zero_mul, mul_zero])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gz1 := L.alg.ne_zero _ _ z1
  have gz2 := L.alg.ne_zero _ _ z2
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1, hb2]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     generalize P.pow (d * I.sin (e + f * x)) (m) = Q0 at *
     generalize P.pow (a + b * I.tan (e + f * x) ^ 2) (p) = Q1 at *
     generalize P.pow (I.fn .sec (e + f * x) ^ 2) (m * 2⁻¹) = Q2 at *
     generalize P.pow (I.tan (e + f * x)) (m) = Q3 at *
     generalize hB1 : a + b * I.tan (e + f * x) ^ 2 = B1 at *
     generalize hB2 : I.fn .sec (e + f * x) ^ 2 = B2 at *
     generalize hB0 : d * I.sin (e + f * x) = B0 at *
     generalize hB3 : I.tan (e + f * x) = B3 at *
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
       | (clear * - q0 cc0 cs0 cs1 hB0 hB1 hB2 hB3; grind)
       | grind
       | (clear * - q0 c0 p0 cc0 cs0 cs1 hB0 hB1 hB2 hB3 n1 n2 zn1 zn2; grind))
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

theorem rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.conditions rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.body rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (hasNonzeroDerivativeNear_secant_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).congr fun v => by
        slope_values [rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts]
        try ring⟩
  · exact ⟨hF.mono fun v hv => by
        slope_values [rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts] at ⊢
        try first
          | grind
          | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
      (hasNonzeroDerivativeNear_tangent (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).congr fun v => by
        slope_values [rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts]
        try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.heads rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.heads]) rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_07Rule011SinPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts]))

theorem rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.conditions rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.body F'
      [((.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)), (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.conditions F' rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.result
      rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.integrals rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  casesm* _ ∧ _
  have q0 := L.fn.sq (e + f * x)
  have c0 : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by assumption : I.fnDefined .sec (e + f * x))
  have Dsec0 := FunctionHasDerivativeAt.sec L.fn (L.fn.sec_of _ c0) rfl
  have Dtan0 := FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ c0) rfl
  have h1 : P.powDefined (d * I.fn .sec (e + f * x)) (m) := by assumption
  have n1 := L.pow.ne_zero _ _ h1
  have h2 : P.powDefined (a + b * I.tan (e + f * x) ^ 2) (p) := by assumption
  have n2 := L.pow.ne_zero _ _ h2
  have z1 : P.powDefined (I.fn .sec (e + f * x) ^ 2) (m * 2⁻¹) := by assumption
  have zn1 := L.pow.ne_zero _ _ z1
  obtain ⟨d0, e0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (m * 2⁻¹ + -1) z1 z1 (by push_cast; ring)
  have f0 := L.alg.ne_zero _ _ d0
  have hb0 : 1 + I.ext.fn "ff" [e, f] ^ 2 * (I.tan (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = I.fn .sec (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have hb1 : a + b * I.ext.fn "ff" [e, f] ^ 2 * (I.tan (e + f * x) * (I.ext.fn "ff" [e, f])⁻¹) ^ 2 = a + b * I.tan (e + f * x) ^ 2 := by
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | ring1
      | ((try simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]); field_simp; grind)
  have u0 : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; grind
  have v0 : I.fn .sec (e + f * x) ≠ 0 := by rw [L.fn.sec_eq]; exact inv_ne_zero c0
  have w0 : 1 + I.tan (e + f * x) ^ 2 ≠ 0 := by rw [← u0]; exact pow_ne_zero 2 v0
  have p0 : ¬f = 0 := by first | assumption | grind
  have cc0 : d ≠ 0 := fun h => n1 (by rw [h, zero_mul])
  have gh1 := L.alg.ne_zero _ _ h1
  have gh2 := L.alg.ne_zero _ _ h2
  have gz1 := L.alg.ne_zero _ _ z1
  all_goals try constructorm* _ ∧ _
  all_goals try simp only [hb0, hb1]
  all_goals try
    (refine Eq.trans ?_ (Eq.refl _)
     try rw [e0]
     generalize P.pow (d * I.fn .sec (e + f * x)) (m) = Q0 at *
     generalize P.pow (a + b * I.tan (e + f * x) ^ 2) (p) = Q1 at *
     generalize P.pow (I.fn .sec (e + f * x) ^ 2) (m * 2⁻¹) = Q2 at *
     generalize hB1 : a + b * I.tan (e + f * x) ^ 2 = B1 at *
     generalize hB0 : d * I.fn .sec (e + f * x) = B0 at *
     generalize hB2 : I.fn .sec (e + f * x) ^ 2 = B2 at *
     try simp only [Int.reduceNeg, zpow_neg, zpow_ofNat, zpow_one, zpow_zero, mul_one, mul_pow, mul_zpow, inv_zpow]
     field_simp
     first
       | done
       | ring1
       | (clear * - u0 cc0 hB0 hB1 hB2; grind)
       | grind
       | (clear * - u0 v0 w0 p0 cc0 hB0 hB1 hB2 n1 n2 zn1; grind))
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

theorem rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.conditions rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.body rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (hasNonzeroDerivativeNear_secant_square (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).congr fun v => by
      slope_values [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.heads rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts.heads]) rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_07Rule023SecPowerTimesPowerOfQuadraticBinomialInTanSubstitutionAwayFromBranchCuts]))

end OSR.Rubi
