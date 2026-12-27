module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ExponentialBases

@[expose] public section

/-!
# Rubi section 6.7.7: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi06_07_07Rule009ExpTimesSinhPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi06_07_07Rule009ExpTimesSinhPowerRewriting.conditions rubi06_07_07Rule009ExpTimesSinhPowerRewriting.body F'
      [((.app2 .add (.int (-1)) (.app1 .exp (.app2 .mul (.int 2)
        (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule009ExpTimesSinhPowerRewriting.conditions F' rubi06_07_07Rule009ExpTimesSinhPowerRewriting.result rubi06_07_07Rule009ExpTimesSinhPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi06_07_07Rule009ExpTimesSinhPowerRewriting] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 := L.fn.exp_ne (d + e * x)
  have E1 := L.fn.exp_ne (n * (d + e * x))
  have c := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : I.exp (2 * (d + e * x)) = I.exp (d + e * x) ^ 2 := by rw [two_mul, L.fn.exp_add, sq]
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have h5 := L.alg.ne_zero _ _ hF2
  have v0 := u0
  refine ⟨⟨⟨hF1, hz⟩, E1⟩, ⟨⟨E1, ⟨hf, u0⟩, hF2⟩, w0, hz⟩, ?_, ?_⟩
  · rw [e2] at w0 ⊢
    rw [s] at v0 ⊢
    rw [c]
    clear hB c s e2 h4 h5
    generalize I.exp (d + e * x) = E at *
    generalize I.exp (n * (d + e * x)) = E' at *
    have v1 := left_ne_zero_of_mul v0
    have v2 : E ^ 2 - 1 ≠ 0 := by
      refine fun h => v1 ?_
      field_simp
      linear_combination h
    have w1 : -1 + E ^ 2 = E ^ 2 - 1 := by ring
    have w2 : E - E⁻¹ = (E ^ 2 - 1) * E⁻¹ := by field_simp
    have w3 : E + E⁻¹ = (E ^ 2 + 1) * E⁻¹ := by field_simp
    rw [w1, w2, w3]
    generalize hW : E ^ 2 - 1 = W at *
    have hE : E ^ 2 = W + 1 := by rw [← hW]; ring
    field_simp
    grind
  · generalize P.pow (-1 + I.exp (2 * (d + e * x))) n = X1 at *
    generalize P.pow (I.fn .sinh (d + e * x)) n = X2 at *
    field_simp

theorem rubi06_07_07Rule009ExpTimesSinhPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule009ExpTimesSinhPowerRewriting.heads rubi06_07_07Rule009ExpTimesSinhPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule009ExpTimesSinhPowerRewriting.heads], fun E _ => rubi06_07_07Rule009ExpTimesSinhPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi06_07_07Rule009ExpTimesSinhPowerRewriting] at hc hx ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 : 0 < (FieldInterpretation.real.withHeadInterpretation E).exp (d + e * x) := Real.exp_pos _
  have c' := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : (FieldInterpretation.real.withHeadInterpretation E).exp (2 * (d + e * x)) = (FieldInterpretation.real.withHeadInterpretation E).exp (d + e * x)
      ^ 2 := by
    rw [two_mul, L.fn.exp_add, sq]
  refine powDefined_of_eq_pos_mul_real hx.2.2 (k := (2 * (FieldInterpretation.real.withHeadInterpretation E).exp (d + e * x))⁻¹)
      (by positivity) ?_
  rw [s, e2]
  field_simp
  ring

theorem rubi06_07_07Rule009ExpTimesSinhPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_07Rule009ExpTimesSinhPowerRewriting.conditions rubi06_07_07Rule009ExpTimesSinhPowerRewriting.body rubi06_07_07Rule009ExpTimesSinhPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi06_07_07Rule009ExpTimesSinhPowerRewriting] at hc'
  simp only [rubi06_07_07Rule009ExpTimesSinhPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by slope_values [rubi06_07_07Rule009ExpTimesSinhPowerRewriting], (hasNonzeroDerivativeNear_exp t (-1) (2 * env "d")
      (one_ne_zero) (mul_ne_zero (two_ne_zero) hc'.2.2.1)).congr fun v => by
        slope_values [rubi06_07_07Rule009ExpTimesSinhPowerRewriting]
        rw [one_mul]; exact congrArg (fun y => -1 + Complex.exp y) (by ring)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi06_07_07Rule009ExpTimesSinhPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule009ExpTimesSinhPowerRewriting.heads rubi06_07_07Rule009ExpTimesSinhPowerRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi06_07_07Rule009ExpTimesSinhPowerRewriting.heads]) rubi06_07_07Rule009ExpTimesSinhPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi06_07_07Rule009ExpTimesSinhPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi06_07_07Rule009ExpTimesSinhPowerRewriting]))

theorem rubi06_07_07Rule010ExpTimesCoshPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi06_07_07Rule010ExpTimesCoshPowerRewriting.conditions rubi06_07_07Rule010ExpTimesCoshPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.int 2)
        (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule010ExpTimesCoshPowerRewriting.conditions F' rubi06_07_07Rule010ExpTimesCoshPowerRewriting.result rubi06_07_07Rule010ExpTimesCoshPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi06_07_07Rule010ExpTimesCoshPowerRewriting] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 := L.fn.exp_ne (d + e * x)
  have E1 := L.fn.exp_ne (n * (d + e * x))
  have c := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : I.exp (2 * (d + e * x)) = I.exp (d + e * x) ^ 2 := by rw [two_mul, L.fn.exp_add, sq]
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have h5 := L.alg.ne_zero _ _ hF2
  have v0 := u0
  refine ⟨⟨⟨hF1, hz⟩, E1⟩, ⟨⟨E1, ⟨hf, u0⟩, hF2⟩, w0, hz⟩, ?_, ?_⟩
  · rw [e2] at w0 ⊢
    rw [c] at v0 ⊢
    rw [s]
    clear hB c s e2 h4 h5
    generalize I.exp (d + e * x) = E at *
    generalize I.exp (n * (d + e * x)) = E' at *
    have v1 := left_ne_zero_of_mul v0
    have v2 : E ^ 2 + 1 ≠ 0 := by
      refine fun h => v1 ?_
      field_simp
      linear_combination h
    have w1 : 1 + E ^ 2 = E ^ 2 + 1 := by ring
    have w2 : E - E⁻¹ = (E ^ 2 - 1) * E⁻¹ := by field_simp
    have w3 : E + E⁻¹ = (E ^ 2 + 1) * E⁻¹ := by field_simp
    rw [w1, w2, w3]
    generalize hW : E ^ 2 + 1 = W at *
    have hE : E ^ 2 = W - 1 := by rw [← hW]; ring
    field_simp
    grind
  · generalize P.pow (1 + I.exp (2 * (d + e * x))) n = X1 at *
    generalize P.pow (I.fn .cosh (d + e * x)) n = X2 at *
    field_simp

theorem rubi06_07_07Rule010ExpTimesCoshPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule010ExpTimesCoshPowerRewriting.heads rubi06_07_07Rule010ExpTimesCoshPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule010ExpTimesCoshPowerRewriting.heads], fun E _ => rubi06_07_07Rule010ExpTimesCoshPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi06_07_07Rule010ExpTimesCoshPowerRewriting] at hc hx ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 : 0 < (FieldInterpretation.real.withHeadInterpretation E).exp (d + e * x) := Real.exp_pos _
  have c' := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : (FieldInterpretation.real.withHeadInterpretation E).exp (2 * (d + e * x)) = (FieldInterpretation.real.withHeadInterpretation E).exp (d + e * x)
      ^ 2 := by
    rw [two_mul, L.fn.exp_add, sq]
  refine powDefined_of_eq_pos_mul_real hx.2.2 (k := (2 * (FieldInterpretation.real.withHeadInterpretation E).exp (d + e * x))⁻¹)
      (by positivity) ?_
  rw [c', e2]
  field_simp
  ring

theorem rubi06_07_07Rule010ExpTimesCoshPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_07Rule010ExpTimesCoshPowerRewriting.conditions rubi06_07_07Rule010ExpTimesCoshPowerRewriting.body rubi06_07_07Rule010ExpTimesCoshPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi06_07_07Rule010ExpTimesCoshPowerRewriting] at hc'
  simp only [rubi06_07_07Rule010ExpTimesCoshPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by slope_values [rubi06_07_07Rule010ExpTimesCoshPowerRewriting], (hasNonzeroDerivativeNear_exp t (1) (2 * env "d")
      (one_ne_zero) (mul_ne_zero (two_ne_zero) hc'.2.2.1)).congr fun v => by
        slope_values [rubi06_07_07Rule010ExpTimesCoshPowerRewriting]
        rw [one_mul]; exact congrArg (fun y => 1 + Complex.exp y) (by ring)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi06_07_07Rule010ExpTimesCoshPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule010ExpTimesCoshPowerRewriting.heads rubi06_07_07Rule010ExpTimesCoshPowerRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi06_07_07Rule010ExpTimesCoshPowerRewriting.heads]) rubi06_07_07Rule010ExpTimesCoshPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi06_07_07Rule010ExpTimesCoshPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi06_07_07Rule010ExpTimesCoshPowerRewriting]))

theorem rubi06_07_07Rule023ExpTimesSechPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi06_07_07Rule023ExpTimesSechPowerRewriting.conditions rubi06_07_07Rule023ExpTimesSechPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.int 2)
        (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule023ExpTimesSechPowerRewriting.conditions F' rubi06_07_07Rule023ExpTimesSechPowerRewriting.result rubi06_07_07Rule023ExpTimesSechPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi06_07_07Rule023ExpTimesSechPowerRewriting] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 := L.fn.exp_ne (d + e * x)
  have E1 := L.fn.exp_ne (n * (d + e * x))
  have c := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : I.exp (2 * (d + e * x)) = I.exp (d + e * x) ^ 2 := by rw [two_mul, L.fn.exp_add, sq]
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have h5 := L.alg.ne_zero _ _ hF2
  have v0 := L.fn.sech_ne _ hf
  have t := L.fn.tanh_eq (d + e * x)
  refine ⟨⟨hF1, hz, h4⟩, ⟨⟨⟨w0, hz⟩, ⟨hf, u0, .sech L.fn hf rfl⟩, hF2⟩, E1⟩, ?_, ?_⟩
  · rw [t]
    rw [e2] at w0 ⊢
    rw [c] at v0 ⊢
    rw [s]
    clear hB c s e2 h4 h5
    generalize I.exp (d + e * x) = E at *
    generalize I.exp (n * (d + e * x)) = E' at *
    have v1 := left_ne_zero_of_mul v0
    have v2 : E ^ 2 + 1 ≠ 0 := by
      refine fun h => v1 ?_
      field_simp
      linear_combination h
    have w1 : 1 + E ^ 2 = E ^ 2 + 1 := by ring
    have w2 : E - E⁻¹ = (E ^ 2 - 1) * E⁻¹ := by field_simp
    have w3 : E + E⁻¹ = (E ^ 2 + 1) * E⁻¹ := by field_simp
    rw [w1, w2, w3]
    generalize hW : E ^ 2 + 1 = W at *
    have hE : E ^ 2 = W - 1 := by rw [← hW]; ring
    have u2 : I.fn .sech (d + e * x) ≠ 0 := u0
    generalize I.fn .sech (d + e * x) = Y at *
    field_simp
    grind
  · generalize P.pow (1 + I.exp (2 * (d + e * x))) n = X1 at *
    generalize P.pow (I.fn .sech (d + e * x)) n = X2 at *
    field_simp

theorem rubi06_07_07Rule023ExpTimesSechPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule023ExpTimesSechPowerRewriting.heads rubi06_07_07Rule023ExpTimesSechPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule023ExpTimesSechPowerRewriting.heads], fun E _ => rubi06_07_07Rule023ExpTimesSechPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi06_07_07Rule023ExpTimesSechPowerRewriting] at hc hx ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 : 0 < (FieldInterpretation.real.withHeadInterpretation E).exp (d + e * x) := Real.exp_pos _
  have c' := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : (FieldInterpretation.real.withHeadInterpretation E).exp (2 * (d + e * x)) = (FieldInterpretation.real.withHeadInterpretation E).exp (d + e * x)
      ^ 2 := by
    rw [two_mul, L.fn.exp_add, sq]
  have v0 := L.fn.sech_ne _ hx.2.1
  refine powDefined_of_mul_eq_pos_real hx.2.2 (k := 2 * (FieldInterpretation.real.withHeadInterpretation E).exp (d + e * x)) (by positivity)
      ?_
  rw [c'] at v0
  rw [L.fn.sech_eq, c', e2]
  generalize (FieldInterpretation.real.withHeadInterpretation E).exp (d + e * x) = E' at *
  field_simp
  ring

theorem rubi06_07_07Rule023ExpTimesSechPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_07Rule023ExpTimesSechPowerRewriting.conditions rubi06_07_07Rule023ExpTimesSechPowerRewriting.body rubi06_07_07Rule023ExpTimesSechPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi06_07_07Rule023ExpTimesSechPowerRewriting] at hc'
  simp only [rubi06_07_07Rule023ExpTimesSechPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by slope_values [rubi06_07_07Rule023ExpTimesSechPowerRewriting], (hasNonzeroDerivativeNear_exp t (1) (2 * env "d")
      (one_ne_zero) (mul_ne_zero (two_ne_zero) hc'.2.2.1)).congr fun v => by
        slope_values [rubi06_07_07Rule023ExpTimesSechPowerRewriting]
        rw [one_mul]; exact congrArg (fun y => 1 + Complex.exp y) (by ring)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi06_07_07Rule023ExpTimesSechPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule023ExpTimesSechPowerRewriting.heads rubi06_07_07Rule023ExpTimesSechPowerRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi06_07_07Rule023ExpTimesSechPowerRewriting.heads]) rubi06_07_07Rule023ExpTimesSechPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi06_07_07Rule023ExpTimesSechPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi06_07_07Rule023ExpTimesSechPowerRewriting]))

theorem rubi06_07_07Rule024ExpTimesCschPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi06_07_07Rule024ExpTimesCschPowerRewriting.conditions rubi06_07_07Rule024ExpTimesCschPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp
        (.app2 .mul (.int (-2)) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))),
        (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule024ExpTimesCschPowerRewriting.conditions F' rubi06_07_07Rule024ExpTimesCschPowerRewriting.result rubi06_07_07Rule024ExpTimesCschPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi06_07_07Rule024ExpTimesCschPowerRewriting] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 := L.fn.exp_ne (d + e * x)
  have E1 := L.fn.exp_ne (-1 * n * (d + e * x))
  have c := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : I.exp (-2 * (d + e * x)) = (I.exp (d + e * x) ^ 2)⁻¹ := by
    rw [show -2 * (d + e * x) = -((d + e * x) + (d + e * x)) by ring, L.fn.exp_neg, L.fn.exp_add,
      sq]
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have h5 := L.alg.ne_zero _ _ hF2
  have v0 := L.fn.csch_ne _ hf
  have t := L.fn.coth_eq (d + e * x)
  refine ⟨⟨hF1, hz, h4⟩, ⟨⟨⟨w0, hz⟩, ⟨hf, u0, .csch L.fn hf rfl⟩, hF2⟩, E1⟩, ?_, ?_⟩
  · rw [t]
    rw [e2] at w0 ⊢
    rw [s] at v0 ⊢
    rw [c]
    clear hB c s e2 h4 h5
    generalize I.exp (d + e * x) = E at *
    generalize I.exp (-1 * n * (d + e * x)) = E' at *
    have v1 := left_ne_zero_of_mul v0
    have v2 : E ^ 2 - 1 ≠ 0 := by
      refine fun h => v1 ?_
      field_simp
      linear_combination h
    have w1 : 1 + -1 * (E ^ 2)⁻¹ = (E ^ 2 - 1) * (E ^ 2)⁻¹ := by field_simp; ring
    have w2 : E - E⁻¹ = (E ^ 2 - 1) * E⁻¹ := by field_simp
    have w3 : E + E⁻¹ = (E ^ 2 + 1) * E⁻¹ := by field_simp
    rw [w1, w2, w3]
    generalize hW : E ^ 2 - 1 = W at *
    have hE : E ^ 2 = W + 1 := by rw [← hW]; ring
    have u2 : I.fn .csch (d + e * x) ≠ 0 := u0
    generalize I.fn .csch (d + e * x) = Y at *
    field_simp
    grind
  · generalize P.pow (1 + -1 * I.exp (-2 * (d + e * x))) n = X1 at *
    generalize P.pow (I.fn .csch (d + e * x)) n = X2 at *
    generalize I.exp (-1 * n * (d + e * x)) = X3 at *
    field_simp

theorem rubi06_07_07Rule024ExpTimesCschPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule024ExpTimesCschPowerRewriting.heads rubi06_07_07Rule024ExpTimesCschPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule024ExpTimesCschPowerRewriting.heads], fun E _ => rubi06_07_07Rule024ExpTimesCschPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi06_07_07Rule024ExpTimesCschPowerRewriting] at hc hx ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" =
      n at *
  have E0 : 0 < (FieldInterpretation.real.withHeadInterpretation E).exp (d + e * x) := Real.exp_pos _
  have c' := L.fn.cosh_exp (d + e * x)
  have s := L.fn.sinh_exp (d + e * x)
  have e2 : (FieldInterpretation.real.withHeadInterpretation E).exp (-2 * (d + e * x)) =
      ((FieldInterpretation.real.withHeadInterpretation E).exp (d + e * x) ^ 2)⁻¹ := by
    rw [show -2 * (d + e * x) = -((d + e * x) + (d + e * x)) by ring, L.fn.exp_neg, L.fn.exp_add,
      sq]
  have v0 := L.fn.csch_ne _ hx.2.1
  refine powDefined_of_mul_eq_pos_real hx.2.2 (k := 2 * ((FieldInterpretation.real.withHeadInterpretation E).exp (d + e * x))⁻¹)
      (by positivity) ?_
  rw [s] at v0
  rw [L.fn.csch_eq, s, e2]
  generalize (FieldInterpretation.real.withHeadInterpretation E).exp (d + e * x) = E' at *
  have v1 : E' ^ 2 - 1 ≠ 0 := fun h => v0 (by field_simp; linear_combination h)
  field_simp
  ring

theorem rubi06_07_07Rule024ExpTimesCschPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_07Rule024ExpTimesCschPowerRewriting.conditions rubi06_07_07Rule024ExpTimesCschPowerRewriting.body rubi06_07_07Rule024ExpTimesCschPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi06_07_07Rule024ExpTimesCschPowerRewriting] at hc'
  simp only [rubi06_07_07Rule024ExpTimesCschPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by slope_values [rubi06_07_07Rule024ExpTimesCschPowerRewriting], (hasNonzeroDerivativeNear_exp t (1) (-2 * env "d")
      (neg_ne_zero.2 one_ne_zero) (mul_ne_zero (neg_ne_zero.2 two_ne_zero) hc'.2.2.1)).congr fun v
        => by
        slope_values [rubi06_07_07Rule024ExpTimesCschPowerRewriting]
        exact congrArg (fun y => 1 + -1 * Complex.exp y) (by ring)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi06_07_07Rule024ExpTimesCschPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule024ExpTimesCschPowerRewriting.heads rubi06_07_07Rule024ExpTimesCschPowerRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi06_07_07Rule024ExpTimesCschPowerRewriting.heads]) rubi06_07_07Rule024ExpTimesCschPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi06_07_07Rule024ExpTimesCschPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi06_07_07Rule024ExpTimesCschPowerRewriting]))

theorem rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting.conditions rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting.body F'
      [((.app1 .cosh (.app2 .add (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.int 2) (.int (-1)))))),
        (.app2 .mul (.int 2) (.var "n")))]) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting.conditions F' rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting.result rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting] at hc hF hz ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f, env "g" = g, env "n" = n at *
  obtain ⟨hg, hc⟩ := hc
  obtain rfl : f = g := by linear_combination hg
  obtain ⟨hF1, hf, hF2⟩ := hF
  have u0 := L.pow.ne_zero _ _ hF2
  have w0 := L.pow.ne_zero _ _ hz
  have h4 := L.alg.ne_zero _ _ hz
  have E0 := L.fn.exp_ne (d * 2⁻¹ + e * x * 2⁻¹)
  have e2 : I.exp (d + e * x) = I.exp (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    rw [sq, ← L.fn.exp_add]
    congr 1
    ring
  have q := L.fn.hsq (d * 2⁻¹ + e * x * 2⁻¹)
  have c : I.fn .cosh (d + e * x) = 2 * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 - 1 := by
    rw [L.fn.cosh_exp, L.fn.cosh_exp, e2]
    generalize I.exp (d * 2⁻¹ + e * x * 2⁻¹) = E at *
    field_simp
    ring
  have s : I.fn .sinh (d + e * x) = 2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) *
      I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) := by
    rw [L.fn.sinh_exp, L.fn.sinh_exp, L.fn.cosh_exp, e2]
    generalize I.exp (d * 2⁻¹ + e * x * 2⁻¹) = E at *
    field_simp
    ring
  refine ⟨⟨hF1, L.cosh_defined _, hz⟩, ⟨⟨⟨hf, u0⟩, hF2⟩, ⟨L.cosh_defined _, w0⟩, hz⟩, ?_, ?_⟩
  · rw [c] at u0 ⊢
    rw [s]
    generalize I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) = C at *
    generalize I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) = S at *
    have f0 := hc.2.2.1
    rw [show f + f * (2 * C ^ 2 - 1) = 2 * f * C ^ 2 by ring]
    field_simp
    ring
  · generalize P.pow (I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹)) (2 * n) = X1 at *
    field_simp

theorem rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting.heads rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting.heads], fun E _ => rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting] at hc hx ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" =
      f, env "g" = g, env "n" = n at *
  exact .inl (Real.cosh_pos _)

theorem rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting.conditions rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting] at hc'
  simp only [rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun v => by
      slope_values [rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting]
      trivial, (hasNonzeroDerivativeNear_cosh t (env "d" * 2⁻¹)
      (mul_ne_zero hc'.2.2.2.2.1 (inv_ne_zero two_ne_zero))).congr fun v => by
        slope_values [rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting]
        exact congrArg Complex.cosh (by ring)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting.heads rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting.heads]) rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi06_07_07Rule029ExpTimesPowerOfLinearInCoshRewriting]))

end OSR.Rubi
