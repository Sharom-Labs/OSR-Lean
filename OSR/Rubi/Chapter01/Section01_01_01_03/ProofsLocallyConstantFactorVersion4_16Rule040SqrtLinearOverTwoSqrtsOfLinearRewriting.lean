module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 1.1.1.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.body F'
      [((.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))),
        (.pow (.int 2) (.int (-1)))), ((.app2 .mul (.app2 .mul (.var "b")
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
        (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.conditions F' rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.result rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have kn0 : ((((-1) * a) * d) + (b * c)) ≠ 0 := by
    first
      | exact fun h => q2 (by rw [h, zero_mul])
      | grind
  have kd0 : b ≠ 0 := by first | exact fun h => q2 (by rw [h, inv_zero, mul_zero]) | grind
  have kn1 : ((((-1) * a) * f) + (b * e)) ≠ 0 := by
    first
      | exact fun h => q4 (by rw [h, zero_mul])
      | grind
  have kd1 : b ≠ 0 := by first | exact fun h => q4 (by rw [h, inv_zero, mul_zero]) | grind
  have hD0 : ((b * c) + (((-1) * a) * d)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have hD1 : ((b * e) + (((-1) * a) * f)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have oh0 : (((b * e) * (((b * e) + (((-1) * a) * f)))⁻¹) +
      (((b * f) * x) * (((b * e) + (((-1) * a) * f)))⁻¹)) =
      ((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh0]
  have oh1 : (((b * c) * (((b * c) + (((-1) * a) * d)))⁻¹) +
      (((b * d) * x) * (((b * c) + (((-1) * a) * d)))⁻¹)) =
      ((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh1]
  have dv00 : P.powDefined (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) ((2)⁻¹) := by
      grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) ((2)⁻¹)
      (I.root (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) ((2)⁻¹) := by
      grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerEquals P (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) ((2)⁻¹)
      (I.root (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) 2) :=
      ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have e0 : (e + (f * x)) = (((b * e) + (((-1) * a) * f)) * (b)⁻¹) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) := by
    first | done | exact (by
      have h := mul_inv_cancel₀ hD1; have h1 := mul_inv_cancel₀ kd0
      linear_combination (-((e + (f * x))) * b * (b)⁻¹) * h - ((e + (f * x))) * h1)
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((e + (f * x))) 2 := by grind
  have u0n : (e + (f * x)) ≠ 0 := by
    rw [e0]
    first
      | exact mul_ne_zero (mul_ne_zero (by assumption) (inv_ne_zero (by assumption)))
            (by assumption)
      | simp_all
  have u00 : PowerEquals P ((e + (f * x))) ((2)⁻¹) (I.root ((e + (f * x))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((f * 1)) * ((e + (f * x)))⁻¹ = (((b * (f * 1)) * (((b * e) + (((-1) * a) * f)))⁻¹)) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹))⁻¹ := logDeriv_eq_of_constant_multiple u0n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (c + (d * x)) = (((b * c) + (((-1) * a) * d)) * (b)⁻¹) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) := by
    first | done | exact (by
      have h := mul_inv_cancel₀ hD0; have h1 := mul_inv_cancel₀ kd0
      linear_combination (-((c + (d * x))) * b * (b)⁻¹) * h - ((c + (d * x))) * h1)
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru1 : I.rootDefined ((c + (d * x))) 2 := by grind
  have u1n : (c + (d * x)) ≠ 0 := by
    rw [e1]
    first
      | exact mul_ne_zero (mul_ne_zero (by assumption) (inv_ne_zero (by assumption)))
            (by assumption)
      | simp_all
  have u10 : PowerEquals P ((c + (d * x))) ((2)⁻¹) (I.root ((c + (d * x))) 2) :=
      ⟨L.root_pow _ _ ru1 u1n, L.pow_half _ u1n⟩
  have nu10 := u10.ne_zero L
  have l1 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((b * (d * 1)) * (((b * c) + (((-1) * a) * d)))⁻¹)) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹))⁻¹ := logDeriv_eq_of_constant_multiple u1n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((2)⁻¹) * l0 + (((-1) * (2)⁻¹)) * l1
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    generalize ((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹) = v0b at *
    generalize ((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹) = v1b at *
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (e + (f * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    try simp only [L.pow.pow_int, zpow_neg_one]
    try generalize I.root v0b 2 = yv0 at *
    try generalize I.root v1b 2 = yv1 at *
    try generalize I.root u0b 2 = yv2 at *
    try generalize I.root u1b 2 = yv3 at *
    try obtain rfl := sq0
    try obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.heads rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.heads], fun E _ => rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((((-1) * env "a") * env "d") + (env "b" * env "c"))
      * (env "b")⁻¹) := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at h
      exact h)
  have hk1 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < (((((-1) * env "a") * env "f") + (env "b" * env "e"))
      * (env "b")⁻¹) := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q3
      slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at h
      exact h)
  have u1 : (env "e" + (env "f" * x)) ≠ 0 := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
    refine (InterpretationLawsNearPoint.realWithHeads E).linear_base_ne_zero_of_eventually_defined (a := env "e") (b := env "f")
      (f := fun x => (env "e" + (env "f" * x))) (hF.mono fun v hv => ?_)
      (fun y => by ring) (by grind)
    slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at hv
    exact (by grind)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hc
  have kn0 : ((((-1) * a) * d) + (b * c)) ≠ 0 := by
    first
      | exact fun h => q2 (by rw [h, zero_mul])
      | grind
  have kd0 : b ≠ 0 := by first | exact fun h => q2 (by rw [h, inv_zero, mul_zero]) | grind
  have kn1 : ((((-1) * a) * f) + (b * e)) ≠ 0 := by
    first
      | exact fun h => q4 (by rw [h, zero_mul])
      | grind
  have kd1 : b ≠ 0 := by first | exact fun h => q4 (by rw [h, inv_zero, mul_zero]) | grind
  have hD0 : ((b * c) + (((-1) * a) * d)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have hD1 : ((b * e) + (((-1) * a) * f)) ≠ 0 := by
    first
      | grind
      | exact fun h => kn0 (by linear_combination h)
      | exact fun h => kn0 (by linear_combination -h)
      | exact fun h => kn1 (by linear_combination h)
      | exact fun h => kn1 (by linear_combination -h)
  have e0 : (c + (d * x)) = ((((((-1) * a) * d) + (b * c)) * (b)⁻¹)) *
      (((b * (c + (d * x))) * (((b * c) + (((-1) * a) * d)))⁻¹)) := by
    first
      | (rw [show ((((-1) * a) * d) + (b * c)) = ((b * c) + (((-1) * a) * d)) by ring]; field_simp;
            done)
      | (rw [show ((((-1) * a) * d) + (b * c)) = ((b * c) + (((-1) * a) * d)) by ring]; field_simp;
            ring1)
      | grind
      | (field_simp; ring1)
      | (field_simp; grind)
      | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := by first | exact L.ne_zero_of_root_ne_zero (by grind) (by grind) | grind
  have e1 : (e + (f * x)) = ((((((-1) * a) * f) + (b * e)) * (b)⁻¹)) *
      (((b * (e + (f * x))) * (((b * e) + (((-1) * a) * f)))⁻¹)) := by
    first
      | (rw [show ((((-1) * a) * f) + (b * e)) = ((b * e) + (((-1) * a) * f)) by ring]; field_simp;
            done)
      | (rw [show ((((-1) * a) * f) + (b * e)) = ((b * e) + (((-1) * a) * f)) by ring]; field_simp;
            ring1)
      | grind
      | (field_simp; ring1)
      | (field_simp; grind)
      | (field_simp; done)
  refine ⟨?_, ?_⟩
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk0 e0
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u1) hk1 e1

theorem rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.body rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at hc'
  simp only [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "b") * (env "d") *
        ((((env "b") * (env "c")) + (((-1) * (env "a")) * (env "d"))))⁻¹) (by grind)).const_add
        ((env "b") * (env "c") * ((((env "b") * (env "c")) +
        (((-1) * (env "a")) * (env "d"))))⁻¹)).congr fun v => by
      slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "b") * (env "f") *
        ((((env "b") * (env "e")) + (((-1) * (env "a")) * (env "f"))))⁻¹) (by grind)).const_add
        ((env "b") * (env "e") * ((((env "b") * (env "e")) +
        (((-1) * (env "a")) * (env "f"))))⁻¹)).congr fun v => by
      slope_values [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.heads rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting.heads]) rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_01_01_03Version4_16Rule040SqrtLinearOverTwoSqrtsOfLinearRewriting]))

end OSR.Rubi
