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

theorem rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.pow (.int 2) (.int (-1)))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "f") (.var "x"))
        (.pow (.var "e") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.conditions F' rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.result rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have rv00 := L.root_of_half _ _ 1 dv00 (by norm_num)
  have v00 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) ((2)⁻¹) (I.root ((1 + ((d * x) * (c)⁻¹))) 2) :=
      ⟨dv00, L.pow_half _ v00n⟩
  have nv00 := v00.ne_zero L
  have dv10 : P.powDefined ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have rv10 := L.root_of_half _ _ 1 dv10 (by norm_num)
  have v10 : PowerEquals P ((1 + ((f * x) * (e)⁻¹))) ((2)⁻¹) (I.root ((1 + ((f * x) * (e)⁻¹))) 2) :=
      ⟨dv10, L.pow_half _ v10n⟩
  have nv10 := v10.ne_zero L
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru0 : I.rootDefined ((c + (d * x))) 2 := by grind
  have u0n : (c + (d * x)) ≠ 0 := by
    rw [e0]
    simp_all
  have u00 : PowerEquals P ((c + (d * x))) ((2)⁻¹) (I.root ((c + (d * x))) 2) :=
      ⟨L.root_pow _ _ ru0 u0n, L.pow_half _ u0n⟩
  have nu00 := u00.ne_zero L
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((d * 1)) * ((c + (d * x)))⁻¹ = (((d * 1) * (c)⁻¹)) * ((1 + ((d * x) * (c)⁻¹)))⁻¹ :=
      logDeriv_eq_of_constant_multiple u0n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have e1 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have ru1 : I.rootDefined ((e + (f * x))) 2 := by grind
  have u1n : (e + (f * x)) ≠ 0 := by
    rw [e1]
    simp_all
  have u10 : PowerEquals P ((e + (f * x))) ((2)⁻¹) (I.root ((e + (f * x))) 2) :=
      ⟨L.root_pow _ _ ru1 u1n, L.pow_half _ u1n⟩
  have nu10 := u10.ne_zero L
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u1n (by rw [e1]; simp)
  have l1 : ((f * 1)) * ((e + (f * x)))⁻¹ = (((f * 1) * (e)⁻¹)) * ((1 + ((f * x) * (e)⁻¹)))⁻¹ :=
      logDeriv_eq_of_constant_multiple u1n v10n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (((-1) * (2)⁻¹)) * l0 + (((-1) * (2)⁻¹)) * l1
  · have sq0 := L.root_sq _ rv00
    have sq1 := L.root_sq _ rv10
    obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * x)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n ⊢
    obtain ⟨u1b, hu1⟩ : ∃ u, u = (e + (f * x)) := ⟨_, rfl⟩
    have f1 := hu1.trans e1
    simp only [← hu1] at nu10 u1n ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    generalize (1 + ((f * x) * (e)⁻¹)) = v1b at *
    try simp only [L.pow.pow_int, zpow_neg_one]
    generalize I.root v0b 2 = yv0 at *
    generalize I.root v1b 2 = yv1 at *
    generalize I.root u0b 2 = yv2 at *
    generalize I.root u1b 2 = yv3 at *
    obtain rfl := sq0
    obtain rfl := sq1
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.heads rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.heads], fun E _ => rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hc hx ⊢
  have hk0 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at h
      exact h)
  have hk1 : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "e" := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q3
      slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at h
      exact h)
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have e0 : (c + (d * x)) = (c) * ((1 + ((d * x) * (c)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (c + (d * x)) ≠ 0 := by first | exact L.ne_zero_of_root_ne_zero (by grind) (by grind) | grind
  have e1 : (e + (f * x)) = (e) * ((1 + ((f * x) * (e)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u1 : (e + (f * x)) ≠ 0 := by first | exact L.ne_zero_of_root_ne_zero (by grind) (by grind) | grind
  refine ⟨?_, ?_⟩
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk0 e0
  · exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u1) hk1 e1

theorem rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.body rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hc'
  simp only [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting] at hv ⊢
      grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "f") * ((env "e"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.heads rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting.heads]) rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_03Rule048OneOverProductOfSqrtXAndTwoSqrtsOfLinearRewriting]))

end OSR.Rubi
