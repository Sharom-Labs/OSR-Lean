module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedOffCutConjugateRadicand
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantPairs
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.5.2.1: a factor with the radicand a - b csc(e + f x), off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.conditions rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.conditions F' rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.result
      rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.integrals rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  slope_values [rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨h1, ⟨j, hj⟩, b0, f0⟩ := hc
  obtain ⟨⟨hs, hX⟩, -, hC⟩ := hF
  have a0 : a ≠ 0 := fun h => b0 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [h] at h1; linear_combination -h1))
  have s0 := L.fn.csc_ne _ hs
  have hct := L.fn.cot_of _ s0
  have D1 := FunctionHasDerivativeAt.cot L.fn hct rfl
  have D2 := FunctionHasDerivativeAt.csc L.fn hs rfl
  have q := L.fn.sq (e + f * x)
  have ut : I.fn .csc (e + f * x) ^ 2 = 1 + I.fn .cot (e + f * x) ^ 2 := by
    rw [L.fn.csc_eq, L.fn.cot_eq]
    field_simp
    linear_combination -q
  have u0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have X0 := L.pow.ne_zero _ _ hX
  have Y0 := L.pow.ne_zero _ _ hz
  have rX := L.root_of_half _ _ (j + 1) hX (by push_cast; linear_combination hj)
  have rY := L.root_of_half _ _ 1 hz (by norm_num)
  have RX := L.root_sq _ rX
  have RY := L.root_sq _ rY
  have RX0 := L.root_ne_zero rX X0
  have RY0 := L.root_ne_zero rY Y0
  have F0 := mul_ne_zero (L.alg.ne_zero _ _ hX) (L.alg.ne_zero _ _ hC)
  have hXY : (a + b * I.fn .csc (e + f * x)) * (a + -1 * b * I.fn .csc (e + f * x)) = -(a ^ 2) * I.fn .cot (e + f * x) ^ 2 := by
    linear_combination I.fn .csc (e + f * x) ^ 2 * h1 - a ^ 2 * ut
  have t0 : I.fn .cot (e + f * x) ≠ 0 := fun h => mul_ne_zero X0 Y0 (by rw [hXY, h]; ring)
  have sl := logarithmic_derivative_div_two_sqrt_eq_zero (X' := b * (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f)) (Y' := -1 * b * (-(I.fn .csc (e + f * x) * I.fn .cot (e + f * x)) * f))
    (t' := -(1 + I.fn .cot (e + f * x) ^ 2) * f) X0 Y0 t0 hXY (by
      linear_combination -2 * I.fn .csc (e + f * x) ^ 2 * I.fn .cot (e + f * x) * f * h1 + 2 * a ^ 2 * I.fn .cot (e + f * x) * f * ut)
  have p1 : P.powDefined (a + b * I.fn .csc (e + f * x)) (m + -1 * 2⁻¹) := by rw [hj]; exact L.pow.int_defined _ j X0
  have eX : P.pow (a + b * I.fn .csc (e + f * x)) m = I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x)) ^ j := by
    rw [show m = 2⁻¹ + (j : 𝕜) by linear_combination hj, L.pow.pow_add_int _ _ _ X0, L.pow_half _ X0]
  have key : I.root (a + b * I.fn .csc (e + f * x)) 2 ^ 2 * I.root (a + -1 * b * I.fn .csc (e + f * x)) 2 ^ 2 = -(a ^ 2) * I.fn .cot (e + f * x) ^ 2 := by rw [RX, RY, hXY]
  refine ⟨⟨hs, D2⟩, ⟨⟨p1, hC⟩, rY, mul_ne_zero u0 RY0⟩, ⟨⟨a0, hct, t0, D1⟩, ⟨f0, ⟨hs, X0, D2⟩, rX⟩, ⟨hs, Y0, D2⟩, rY⟩,
    sl, ?_, .inl F0⟩
  rw [eX, hj, L.pow.pow_int]
  generalize (a + b * I.fn .csc (e + f * x)) ^ j = A at *
  generalize P.pow (c + d * I.fn .csc (e + f * x)) n = V at *
  generalize I.root (a + b * I.fn .csc (e + f * x)) 2 = G at *
  generalize I.root (a + -1 * b * I.fn .csc (e + f * x)) 2 = H at *
  generalize I.fn .cot (e + f * x) = t at *
  generalize I.fn .csc (e + f * x) = u at *
  linear_combination (norm := (field_simp; ring)) (-(G * A * V) / (G ^ 2 * H ^ 2)) * key

theorem rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.conditions rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.body rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at hc' hF
  simp only [rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts] at ⊢
      try first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq],
    (((hasNonzeroDerivativeNear_cosecant (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all) (hF.mono fun v hv => by
      first
        | grind
        | grind [L.fn.tan_of, L.fn.cot_of, L.fn.sec_of, L.fn.csc_of, L.fn.tan_ne, L.fn.cot_ne, L.fn.sec_ne, L.fn.csc_ne, L.pow.ne_zero, L.fn.tan_eq, L.fn.cot_eq])).const_mul (c := -1 * (env "b")) (by grind)).const_add ((env "a"))).congr fun v => by
      slope_values [rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.heads rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts.heads]) rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_branch_cuts_thin_complex
    fun E => rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_02_01Rule039TwoPowersOfLinearInCscSubstitutionAwayFromBranchCuts]))

end OSR.Rubi
