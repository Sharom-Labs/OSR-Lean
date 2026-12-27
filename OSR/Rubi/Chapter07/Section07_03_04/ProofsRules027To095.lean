module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules013To029WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules030To044WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules083To096WithPowersOfLinearInArccothOrArctanh
public import OSR.Toolkit.ArctanhValues
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanhParts
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: square roots of `d + e x²` with `e = -c² d` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem Section07_03_04.squareRootDefinedAndNonzero_one_sub_sq_of_arctanh_defined (V : ArctanhValues I) {c t : 𝕜} (h : I.fnDefined .arctanh (c * t)) : SquareRootDefinedAndNonzero I (1 + -1 * c ^ 2 * t ^ 2) := by
  rw [show 1 + -1 * c ^ 2 * t ^ 2 = 1 + -(c * t) ^ 2 by ring]
  exact ⟨V.root _ h, V.ne _ h⟩

/-- The factor `√(1 - c² x²)/√(d + e x²)` with `e = -c² d` is locally constant. -/
theorem rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting_holds_of_laws (L : InterpretationLaws I P) (V : ArctanhValues I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting.conditions rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting.body rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting.result rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hc
  have h1 := Section07_03_04.squareRootDefinedAndNonzero_one_sub_sq_of_arctanh_defined V (by tauto : I.fnDefined .arctanh (env "c" * t))
  have h0 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 ∧ ¬I.root (env "d" + env "e" * t ^ 2) 2 = 0 := by tauto
  have h2 := L.root_ne_zero h1.1 h1.2
  have h3 := h1.1
  refine ⟨fun _ => 0, _, 0, fun v z => (zero_add _).symm, hasDerivAt_const _ _, L.hasDerivAt_sqrt_one_sub_div_sqrt_zero h1 ⟨h0.1, L.ne_zero_of_root_ne_zero h0.1 h0.2⟩ he, ?_⟩
  have h4 := h0.2
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (generalize I.root (1 + -1 * env "c" ^ 2 * t ^ 2) 2 = s at *
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = r at *
     field_simp
     try ring)

theorem rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting_holds_real : rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting.HoldsForAllExponentsWithHeads rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting.heads], fun E _ => rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting_holds_of_laws (.realWithHeads E) (.realWithHeads E)⟩

theorem rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting_holds_complex : rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting.HoldsForAllExponentsWithHeads rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting.heads], fun E _ => rubi07_03_04Rule027PowerOfLinearInArctanhOverSqrtQuadraticBinomialRewriting_holds_of_laws (.complexWithHeads E) (.complexWithHeads E)⟩

/-- The factor `√(1 - c² x²)/√(d + e x²)` with `e = -c² d` is locally constant. -/
theorem rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_of_laws (L : InterpretationLaws I P) (V : ArctanhValues I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting.conditions rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting.body rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting.result rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hc
  have h1 := Section07_03_04.squareRootDefinedAndNonzero_one_sub_sq_of_arctanh_defined V (by tauto : I.fnDefined .arctanh (env "c" * t))
  have h0 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 ∧ ¬t * I.root (env "d" + env "e" * t ^ 2) 2 = 0 := by tauto
  have h2 := L.root_ne_zero h1.1 h1.2
  have h3 := h1.1
  have h4 := right_ne_zero_of_mul h0.2
  have t0 := left_ne_zero_of_mul h0.2
  refine ⟨fun _ => 0, _, 0, fun v z => (zero_add _).symm, hasDerivAt_const _ _, L.hasDerivAt_sqrt_one_sub_div_sqrt_zero h1 ⟨h0.1, L.ne_zero_of_root_ne_zero h0.1 h4⟩ he, ?_⟩
  have h5 : ¬t * I.root (1 + -1 * env "c" ^ 2 * t ^ 2) 2 = 0 := mul_ne_zero t0 h2
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (generalize I.root (1 + -1 * env "c" ^ 2 * t ^ 2) 2 = s at *
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = r at *
     field_simp
     try ring)

theorem rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_real : rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting.HoldsForAllExponentsWithHeads rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting.heads], fun E _ => rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_of_laws (.realWithHeads E) (.realWithHeads E)⟩

theorem rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_complex : rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting.HoldsForAllExponentsWithHeads rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting.heads], fun E _ => rubi07_03_04Rule095PowerOfLinearInArctanhOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_of_laws (.complexWithHeads E) (.complexWithHeads E)⟩

/-- The derivative of the result of rules 31 and 32, for `W = arctanh(c x)` and `W = arctanh(1/(c x))`. -/
theorem Section07_03_04.hasDerivAt_antiderivative_of_arctanh_div_quadratic_three_halves (L : InterpretationLaws I P) {W : 𝕜 → 𝕜} {a b c d e t : 𝕜} (he : e = -(c ^ 2 * d)) (c0 : ¬c = 0)
    (hU : SquareRootDefinedAndNonzero I (d + e * t ^ 2)) (hW : HasDerivAt W (c * (1 + -1 * c ^ 2 * t ^ 2)⁻¹) t) :
    HasDerivAt (fun v => -1 * b * (c * d * I.root (d + e * v ^ 2) 2)⁻¹ + v * (a + b * W v) * (d * I.root (d + e * v ^ 2) 2)⁻¹)
      ((a + b * W t) * (P.pow (d + e * t ^ 2) (3 * 2⁻¹))⁻¹) t := by
  have r0 := L.root_ne_zero hU.1 hU.2
  have r2 := L.root_sq _ hU.1
  have e1 : d + e * t ^ 2 = d * (1 + -1 * c ^ 2 * t ^ 2) := by rw [he]; ring
  have d0 : ¬d = 0 := left_ne_zero_of_mul (e1 ▸ hU.2)
  have hq : HasDerivAt (fun v => d + e * v ^ 2) (e * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul e).const_add d
  have hR := (HasLogarithmicDerivativeAt.of_deriv hq hU.2).root L hU.1
  have h1 := (hR.2.const_mul (c * d)).fun_inv (mul_ne_zero (mul_ne_zero c0 d0) r0)
  have h2 := (hR.2.const_mul d).fun_inv (mul_ne_zero d0 r0)
  have h3 := (h1.const_mul (-1 * b)).fun_add (((hasDerivAt_id' t).fun_mul ((hW.const_mul b).const_add a)).fun_mul h2)
  have eP : P.pow (d + e * t ^ 2) (3 * 2⁻¹) = I.root (d + e * t ^ 2) 2 ^ 3 := by
    have h4 := (L.pow_int_half (m := 3 * 2⁻¹) (j := 1) (by push_cast; norm_num) hU).2.2
    rw [h4, zpow_one]
    linear_combination -(I.root (d + e * t ^ 2) 2) * r2
  refine h3.congr_deriv ?_
  clear h1 h2 h3 hR hW hq
  rw [eP]
  have e2 : (1 + -1 * c ^ 2 * t ^ 2)⁻¹ = d * (d + e * t ^ 2)⁻¹ := by
    rw [e1, mul_inv, mul_inv_cancel_left₀ d0]
  rw [e2]
  beta_reduce
  generalize W t = y at *
  generalize I.root (d + e * t ^ 2) 2 = s at *
  rw [← r2]
  have e3 : d = s ^ 2 - e * t ^ 2 := by rw [r2]; ring
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  field_simp
  linear_combination -((a + b * y) * c) * e3 + b * t * he

theorem Section07_03_04.squareRootDefinedAndNonzero_of_pow_three_halves_defined (L : InterpretationLaws I P) {z : 𝕜} (h : P.powDefined z (3 * 2⁻¹)) : SquareRootDefinedAndNonzero I z :=
  ⟨L.root_of_half _ _ 2 h (by push_cast; norm_num), L.pow.ne_zero _ _ h⟩

theorem rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm.conditions rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm.body rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨he', c0⟩ := hc
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have key : ∀ᶠ v in 𝓝 t, I.fnDefined .arctanh (env "c" * v) ∧ SquareRootDefinedAndNonzero I (env "d" + env "e" * v ^ 2) := by
    refine hF.mono fun v hv => ⟨by tauto, Section07_03_04.squareRootDefinedAndNonzero_of_pow_three_halves_defined L ?_⟩
    refine hv.2.1.resolve_left fun ⟨n, hn, _⟩ => ?_
    have h0 : ((3 : ℤ) : 𝕜) = ((2 * n : ℤ) : 𝕜) := by
      push_cast
      rw [← hn]
      field_simp
    have := Int.cast_injective h0
    omega
  obtain ⟨hA, hU⟩ := key.self_of_nhds
  refine ⟨_, _, Section07_03_04.hasDerivAt_antiderivative_of_arctanh_div_quadratic_three_halves L he c0 hU (hasDerivAt_arctanh_scale ic hA).2, rfl, key.mono fun v hv => ⟨?_, rfl⟩⟩
  obtain ⟨k1, ⟨k2, k3⟩⟩ := hv
  have d0 : ¬env "d" = 0 := fun h => k3 (by rw [he, h]; ring)
  have k5 := L.root_ne_zero k2 k3
  have k6 := mul_ne_zero (mul_ne_zero c0 d0) k5
  have k7 := mul_ne_zero d0 k5
  tauto

theorem rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi07_03_04Rule031LinearInArctanhOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm.conditions rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm.body rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hc
  have key : ∀ᶠ v in 𝓝 t, I.fnDefined .arctanh (env "c" * v)⁻¹ ∧ SquareRootDefinedAndNonzero I (env "d" + env "e" * v ^ 2) ∧ ¬env "c" * v = 0 := by
    refine hF.mono fun v hv => ⟨by tauto, Section07_03_04.squareRootDefinedAndNonzero_of_pow_three_halves_defined L ?_, by tauto⟩
    refine hv.2.1.resolve_left fun ⟨n, hn, _⟩ => ?_
    have h0 : ((3 : ℤ) : 𝕜) = ((2 * n : ℤ) : 𝕜) := by
      push_cast
      rw [← hn]
      field_simp
    have := Int.cast_injective h0
    omega
  obtain ⟨hA, hU, q0⟩ := key.self_of_nhds
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  refine ⟨_, _, Section07_03_04.hasDerivAt_antiderivative_of_arctanh_div_quadratic_three_halves L he c0 hU (hasDerivAt_arccoth_scale ic q0 hA).2, rfl, key.mono fun v hv => ⟨?_, rfl⟩⟩
  obtain ⟨k1, ⟨k2, k3⟩, k0⟩ := hv
  have d0 : ¬env "d" = 0 := fun h => k3 (by rw [he, h]; ring)
  have k5 := L.root_ne_zero k2 k3
  have k6 := mul_ne_zero (mul_ne_zero c0 d0) k5
  have k7 := mul_ne_zero d0 k5
  tauto

theorem rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm.heads], fun E _ => rubi07_03_04Rule032LinearInArccothOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
