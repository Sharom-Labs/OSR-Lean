module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedOffCutLogarithms
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantSums

@[expose] public section

/-! # Rubi section 4.1.6: logarithms of a + b cos(d + e x) + c sin(d + e x), off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.conditions rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.body rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts] at hc
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts]; tauto,
    ((hasNonzeroDerivativeNear_cosine_add_sine (E := E) (t := t) (b := env "a") (c := env "c") (d := env "d") (.inl (show env "b" ≠ 0 by tauto)) (show env "e" ≠ 0 by tauto)).const_mul
      (show (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "a", env "b", env "d", env "e", env "c"] ≠ 0 by tauto)).congr fun v => by slope_values [rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts]⟩

theorem rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.heads rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.body rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.offCutComplex) rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_01_06Rule021LinearInCosAndSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B, env "C" = C at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, b, d, e, c] = κ at *
  have hp : HasDerivAt (fun v => d + e * v) e t :=
    (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
  have hc := (Complex.hasDerivAt_cos _).comp t hp
  have hs := (Complex.hasDerivAt_sin _).comp t hp
  have hl := (((hc.const_mul b).const_add a).add (hs.const_mul c)).const_mul κ
  obtain ⟨h1, ⟨hκ, κ0⟩, a0, b0, e0⟩ := hcs
  have c0 : c ≠ 0 := by
    rintro rfl
    exact b0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h1))
  have hs' := hC.2.self_of_nhds
  have hL : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (κ * (a + b * (FieldInterpretation.complex.withHeadInterpretation E).cos (d + e * v) + c * (FieldInterpretation.complex.withHeadInterpretation E).sin (d + e * v))) :=
    hC.2.mono fun v hv => Complex.slitPlane_ne_zero hv
  have w0 : a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hs')
  have hl' := hl.clog hs'
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_id' t).const_mul ((2 * a * A - b * B - c * C) / (2 * a ^ 2))).add (hc.const_mul ((-(b * B + c * C) / (2 * a * b * c * e)) * (b)))).add (hs.const_mul ((-(b * B + c * C) / (2 * a * b * c * e)) * (-c)))).add (hl'.const_mul ((a ^ 2 * (b * B - c * C) - 2 * a * A * b ^ 2 + b ^ 2 * (b * B + c * C)) / (2 * a ^ 2 * b * c * e)))).congr_of_eventuallyEq
    (.of_forall fun v => ?_)).congr_deriv ?_
  · simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).cos z = Complex.cos z from fun _ => rfl, show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl,
      show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).ln z = Complex.log z from fun _ => rfl, Pi.add_apply, Function.comp_apply]
    field_simp
    ring
  · simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).cos z = Complex.cos z from fun _ => rfl, show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl,
      Pi.add_apply, Function.comp_apply]
    have q := Complex.sin_sq_add_cos_sq (d + e * t)
    generalize Complex.sin (d + e * t) = s at *
    generalize Complex.cos (d + e * t) = k at *
    linear_combination (norm := (field_simp; ring)) ((2*A*a*b*s + B*a*b*k*s - B*b^2*s + C*a*b*k^2 + C*a*b*s^2 - C*a*b + C*a*c*k*s - C*b*c*s) / ((2 * a ^ 2 * b * c) * (a + b * k + c * s))) * h1 + ((B*a*b^2*c - C*a*b^3) / ((2 * a ^ 2 * b * c) * (a + b * k + c * s))) * q

theorem rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.conditions rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.body rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts] at hc
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts]; tauto,
    ((hasNonzeroDerivativeNear_cosine_add_sine (E := E) (t := t) (b := env "a") (c := env "c") (d := env "d") (.inl (show env "b" ≠ 0 by tauto)) (show env "e" ≠ 0 by tauto)).const_mul
      (show (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "a", env "b", env "d", env "e", env "c"] ≠ 0 by tauto)).congr fun v => by slope_values [rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts]⟩

theorem rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.heads rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.body rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.offCutComplex) rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_01_06Rule022LinearInSinOverLinearInCosAndSinClosedFormAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "C" = C at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, b, d, e, c] = κ at *
  have hp : HasDerivAt (fun v => d + e * v) e t :=
    (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
  have hc := (Complex.hasDerivAt_cos _).comp t hp
  have hs := (Complex.hasDerivAt_sin _).comp t hp
  have hl := (((hc.const_mul b).const_add a).add (hs.const_mul c)).const_mul κ
  obtain ⟨h1, ⟨hκ, κ0⟩, a0, b0, e0⟩ := hcs
  have c0 : c ≠ 0 := by
    rintro rfl
    exact b0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h1))
  have hs' := hC.2.self_of_nhds
  have hL : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (κ * (a + b * (FieldInterpretation.complex.withHeadInterpretation E).cos (d + e * v) + c * (FieldInterpretation.complex.withHeadInterpretation E).sin (d + e * v))) :=
    hC.2.mono fun v hv => Complex.slitPlane_ne_zero hv
  have w0 : a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hs')
  have hl' := hl.clog hs'
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_id' t).const_mul ((2 * a * A - c * C) / (2 * a ^ 2))).add (hc.const_mul ((C / (2 * a * b * e)) * (-b)))).add (hs.const_mul ((C / (2 * a * b * e)) * (c)))).add (hl'.const_mul ((-a ^ 2 * C + 2 * a * c * A + b ^ 2 * C) / (2 * a ^ 2 * b * e)))).congr_of_eventuallyEq
    (.of_forall fun v => ?_)).congr_deriv ?_
  · simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).cos z = Complex.cos z from fun _ => rfl, show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl,
      show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).ln z = Complex.log z from fun _ => rfl, Pi.add_apply, Function.comp_apply]
    field_simp
    ring
  · simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).cos z = Complex.cos z from fun _ => rfl, show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl,
      Pi.add_apply, Function.comp_apply]
    have q := Complex.sin_sq_add_cos_sq (d + e * t)
    generalize Complex.sin (d + e * t) = s at *
    generalize Complex.cos (d + e * t) = k at *
    linear_combination (norm := (field_simp; ring)) ((2*A*a*k + C*a*k*s - C*b*s) / ((2 * a ^ 2 * b) * (a + b * k + c * s))) * h1 + ((C*a*b*c) / ((2 * a ^ 2 * b) * (a + b * k + c * s))) * q

theorem rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts.conditions rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts.body rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts] at hc
  obtain rfl := List.mem_singleton.1 he
  exact ⟨.of_forall fun v => by slope_values [rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts]; tauto,
    ((hasNonzeroDerivativeNear_cosine_add_sine (E := E) (t := t) (b := env "a") (c := env "c") (d := env "d") (.inl (show env "b" ≠ 0 by tauto)) (show env "e" ≠ 0 by tauto)).const_mul
      (show (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "a", env "b", env "d", env "e", env "c"] ≠ 0 by tauto)).congr fun v => by slope_values [rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts]⟩

theorem rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts.heads rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts.body rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts.offCutComplex) rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi04_01_06Rule023LinearInCosOverLinearInCosAndSinClosedFormAwayFromBranchCuts, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "A" = A, env "B" = B at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, b, d, e, c] = κ at *
  have hp : HasDerivAt (fun v => d + e * v) e t :=
    (((hasDerivAt_id' t).const_mul e).const_add d).congr_deriv (mul_one e)
  have hc := (Complex.hasDerivAt_cos _).comp t hp
  have hs := (Complex.hasDerivAt_sin _).comp t hp
  have hl := (((hc.const_mul b).const_add a).add (hs.const_mul c)).const_mul κ
  obtain ⟨h1, ⟨hκ, κ0⟩, a0, b0, e0⟩ := hcs
  have c0 : c ≠ 0 := by
    rintro rfl
    exact b0 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination h1))
  have hs' := hC.2.self_of_nhds
  have hL : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (κ * (a + b * (FieldInterpretation.complex.withHeadInterpretation E).cos (d + e * v) + c * (FieldInterpretation.complex.withHeadInterpretation E).sin (d + e * v))) :=
    hC.2.mono fun v hv => Complex.slitPlane_ne_zero hv
  have w0 : a + b * Complex.cos (d + e * t) + c * Complex.sin (d + e * t) ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hs')
  have hl' := hl.clog hs'
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_id' t).const_mul ((2 * a * A - b * B) / (2 * a ^ 2))).add (hc.const_mul ((B / (2 * a * c * e)) * (-b)))).add (hs.const_mul ((B / (2 * a * c * e)) * (c)))).add (hl'.const_mul ((a ^ 2 * B - 2 * a * b * A + b ^ 2 * B) / (2 * a ^ 2 * c * e)))).congr_of_eventuallyEq
    (.of_forall fun v => ?_)).congr_deriv ?_
  · simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).cos z = Complex.cos z from fun _ => rfl, show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl,
      show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).ln z = Complex.log z from fun _ => rfl, Pi.add_apply, Function.comp_apply]
    field_simp
    ring
  · simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).cos z = Complex.cos z from fun _ => rfl, show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl,
      Pi.add_apply, Function.comp_apply]
    have q := Complex.sin_sq_add_cos_sq (d + e * t)
    generalize Complex.sin (d + e * t) = s at *
    generalize Complex.cos (d + e * t) = k at *
    linear_combination (norm := (field_simp; ring)) ((2*A*a*s + B*a*k*s - B*b*s) / ((2 * a ^ 2 * c) * (a + b * k + c * s))) * h1 + ((B*a*b*c) / ((2 * a ^ 2 * c) * (a + b * k + c * s))) * q

end OSR.Rubi
