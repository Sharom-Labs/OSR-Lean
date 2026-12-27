module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.NoCommonDomain
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 1.1.2.7: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting.conditions rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting.body F'
      [((.app2 .add (.app2 .mul (.int (-1)) (.var "a")) (.app2 .mul
        (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))),
        (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting.conditions F' rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting.result rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨q1, q2⟩ := hc
  have hz0 := hz
  have k0 : ((-1) : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (x) ^ 2)) = ((-1)) * ((((-1) * a) + (((-1) * b) * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (b * (x) ^ 2)) (1 * (4)⁻¹) := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind |
      (have nq := not_integer (x := ((1 * (4)⁻¹) : 𝕜)) 1 4 (by decide) (by norm_num); have pd :=
        @InterpretationLaws.powDefined_of_int_or_powDefined 𝕜 _ I P; grind)
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((((-1) * a) + (((-1) * b) * (x) ^ 2))) ((1 * (4)⁻¹)) *
      (P.pow ((a + (b * (x) ^ 2))) ((1 * (4)⁻¹)))⁻¹ * (P.pow ((((-1) * a) + (((-1) * b) * (x) ^ 2)))
      ((1 * (4)⁻¹)))⁻¹ = (P.pow ((a + (b * (x) ^ 2))) ((1 * (4)⁻¹)))⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ b0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * (2 * x ^ 1 * 1))) (v' := (((-1) * b) * (2 * x ^ 1 * 1))) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-(1 * (4)⁻¹)) * l
  · first
      | linear_combination (1) * ((c + (d * x)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((c + (d * x)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((c + (d * x)))⁻¹ * h5)

theorem rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting.conditions rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting.body rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting] at hc'
  simp only [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((-1) * (env "b"))) (by
      slope_values [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting] at hc
      grind)).const_add (((-1) * (env "a")))).congr fun v => by
      slope_values [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting.heads rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting.heads]) rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting]))

theorem rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting.conditions rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting.conditions F' rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting.result rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (c * (x) ^ 2)) = (a) * ((1 + ((c * (x) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined (a + (c * (x) ^ 2)) (1 * (3)⁻¹) := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind |
      (have nq := not_integer (x := ((1 * (3)⁻¹) : 𝕜)) 1 3 (by decide) (by norm_num); have pd :=
        @InterpretationLaws.powDefined_of_int_or_powDefined 𝕜 _ I P; grind)
  have a0 := L.alg.ne_zero _ _ h1
  have b0 := L.alg.ne_zero _ _ hz0
  have h5 : P.pow ((1 + ((c * (x) ^ 2) * (a)⁻¹))) ((1 * (3)⁻¹)) *
      (P.pow ((a + (c * (x) ^ 2))) ((1 * (3)⁻¹)))⁻¹ * (P.pow ((1 + ((c * (x) ^ 2) * (a)⁻¹)))
      ((1 * (3)⁻¹)))⁻¹ = (P.pow ((a + (c * (x) ^ 2))) ((1 * (3)⁻¹)))⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ b0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (c * (2 * x ^ 1 * 1))) (v' := ((c * (2 * x ^ 1 * 1)) * (a)⁻¹)) u0 v0
      e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-(1 * (3)⁻¹)) * l
  · first
      | linear_combination (1) * ((d + (e * x)))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (1) * ((d + (e * x)))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (1) * ((d + (e * x)))⁻¹ * h5)

theorem rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting.heads rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting.heads], fun E _ => rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((1 * (3)⁻¹) : ℝ) = j) ∨ 0 < env "a" := by
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q2
      slope_values [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have e0 : (a + (c * (x) ^ 2)) = (a) * ((1 + ((c * (x) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have nq := not_integer (x := ((1 * (3)⁻¹) : ℝ)) 1 3 (by decide) (by norm_num)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting.conditions rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting.body rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting] at hc'
  simp only [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := (env "c") * ((env "a"))⁻¹) (by
      slope_values [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting.heads rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting.heads]) rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_07Rule054OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewriting]))

theorem rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.var "n")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))), (.var "p")),
        ((.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d"))
        (.var "x"))) (.pow (.var "c") (.int (-1)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "d") (.int (-1))))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have sc0 : (c + (d * x)) = c * ((1 + ((d * x) * (c)⁻¹))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | grind
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := n) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right
        | exact q7
        | exact q7.imp id And.right
        | exact q8
        | exact q8.imp id And.right) sc0 (by grind) (by grind)
  have sc1 : (a + (b * (x) ^ 2)) = a * (((1 + ((d * x) * (c)⁻¹))) *
      (((c + (((-1) * d) * x)) * (c)⁻¹))) := by
    field_simp
    first
      | ring1
      | linear_combination (1) * q1
      | linear_combination (-1) * q1
      | linear_combination (1) * q2
      | linear_combination (-1) * q2
      | linear_combination (1) * q3
      | linear_combination (-1) * q3
      | linear_combination (1) * q4
      | linear_combination (-1) * q4
      | linear_combination (1) * q5
      | linear_combination (-1) * q5
      | linear_combination (1) * q6
      | linear_combination (-1) * q6
      | linear_combination (1) * q7
      | linear_combination (-1) * q7
      | linear_combination (1) * q8
      | linear_combination (-1) * q8
      | grind
  obtain ⟨sk1, sg1⟩ := L.take_conjugates J (a := 1) (z := ((d * x) * (c)⁻¹)) (p := p) (.inr J.one)
      (by ring1) (by
      first | ring1 | (field_simp; done) | (field_simp; ring1) | grind) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right
        | exact q7
        | exact q7.imp id And.right
        | exact q8
        | exact q8.imp id And.right) sc1 (by grind) (by grind) (by grind)
  obtain ⟨sd0, se0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := c) (p := n) (q := n) 1 0 (-1) ((n + (-1)))
      (by assumption)
    (by assumption) (by push_cast; ring)
  obtain ⟨sd1, se1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := a) (p := p) (q := p) 1 0 (1) ((p + 1))
      (by assumption)
    (by assumption) (by push_cast; ring)
  obtain ⟨sp0, se_0⟩ := L.alg.add ((1 + ((d * x) * (c)⁻¹))) (n) (p) (by grind) (by grind)
  rw [sg0, sg1]
  simp only [se0, se1, se_0, zpow_zero, zpow_one, mul_one]
  have oh0 : ((a * (c)⁻¹) + ((b * (d)⁻¹) * x)) = ((a * (c)⁻¹) + ((b * x) * (d)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh0]
  have dv00 : P.powDefined (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p)
      (P.pow (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d1, w1⟩ := ((PowerEquals.int L v00n (1)).add L v00).congr (b := (p + 1))
      (by push_cast; ring)
  have d2 := v00.1
  have g_a : a ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_c : c ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_d : d ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : ((c + (((-1) * d) * x)) * (c)⁻¹) = (c * (a)⁻¹) * (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) :=
      by
    first
      | done
      | linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((a * c * d))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P (((c + (((-1) * d) * x)) * (c)⁻¹)) (p)
      (P.pow (((c + (((-1) * d) * x)) * (c)⁻¹)) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L u0n (1)).add L u00).congr (b := (p + 1))
      (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : (((((-1) * d) * 1) * (c)⁻¹)) * (((c + (((-1) * d) * x)) * (c)⁻¹))⁻¹ =
      (((b * 1) * (d)⁻¹)) * (((a * (c)⁻¹) + ((b * x) * (d)⁻¹)))⁻¹ := logDeriv_eq_of_constant_multiple u0n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have pb0 : (c + (((-1) * d) * x)) ≠ 0 := fun h => (L.pow.ne_zero _ (p) (by grind) :
      ((c + (((-1) * d) * x)) * (c)⁻¹) ≠ 0) (by rw [h, zero_mul])
  have t0 : ((((-1) * d) * 1)) * ((c + (((-1) * d) * x)))⁻¹ = (((((-1) * d) * 1) * (c)⁻¹)) *
      (((c + (((-1) * d) * x)) * (c)⁻¹))⁻¹ := by
    first | (field_simp; done) | (field_simp; ring1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((p + 1)) * l0 + ((p + 1)) * t0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((c + (((-1) * d) * x)) * (c)⁻¹) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w4 ⊢
    generalize ((a * (c)⁻¹) + ((b * x) * (d)⁻¹)) = v0b at *
    try simp only [w1, w4, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | (simp only [f0]; field_simp; done)
      | (simp only [f0]; field_simp; ring1)

theorem rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
      (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hx ⊢
  have hk1 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q4.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have ha : (∃ j : ℤ, p = j) ∨ 0 < a := q3
  have k1 : a + b * x ^ 2 = a * ((1 + d * x * c⁻¹) * ((c + -1 * d * x) * c⁻¹)) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination x ^ 2 * q1
  obtain ⟨hD, hE⟩ := powDefined_conjugate_factors_real (E := E) (s := 2) two_pos ha (by field_simp; ring) k1
    (by grind)
  have k2 : c + d * x = c * (1 + d * x * c⁻¹) := by
    field_simp
  have hn := powDefined_of_mul_of_int_or_pos_real (E := E) (p := n) (by grind) q2 k2
  have k3 : ((c + -1 * d * x) * c⁻¹) = c * a⁻¹ * (a * c⁻¹ + b * x * d⁻¹) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have hV : (∃ j : ℤ, p = j) ∨ 0 < c * a⁻¹ := by
    rcases ha with h | h
    · exact .inl h
    · exact hk1.imp id fun h1 => mul_pos h1 (inv_pos.2 h)
  have hv := powDefined_of_mul_of_int_or_pos_real (E := E) hE hV k3
  exact ⟨hn, hD, hE, hv⟩

theorem rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((-1) * (env "d")) * ((env "c"))⁻¹) (by grind)).const_add
        ((env "c") * ((env "c"))⁻¹)).congr fun v => by
      slope_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "b") * ((env "d"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "c"))⁻¹))).congr fun v => by
      slope_values [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting.heads]) rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting]))

theorem rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.var "x"))
        (.pow (.var "c") (.int (-1))))), (.var "n")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.var "c") (.int (-1))))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.pow (.var "d") (.int (-1))))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have sc0 : (c + (d * x)) = c * ((1 + ((d * x) * (c)⁻¹))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | grind
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := n) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right
        | exact q7
        | exact q7.imp id And.right
        | exact q8
        | exact q8.imp id And.right) sc0 (by grind) (by grind)
  obtain ⟨sd0, se0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := c) (p := n) (q := n) 1 0 (-1) ((n + (-1)))
      (by assumption)
    (by assumption) (by push_cast; ring)
  rw [sg0]
  simp only [se0, zpow_zero, zpow_one, mul_one]
  have oh0 : ((a * (c)⁻¹) + ((b * (d)⁻¹) * x)) = ((a * (c)⁻¹) + ((b * x) * (d)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh0]
  have dv00 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) (p) (P.pow ((1 + ((d * x) * (c)⁻¹))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have dv01 : P.powDefined ((1 + ((d * x) * (c)⁻¹))) (n) := by grind
  have v01 : PowerEquals P ((1 + ((d * x) * (c)⁻¹))) (n) (P.pow ((1 + ((d * x) * (c)⁻¹))) (n)) :=
      ⟨dv01, rfl⟩
  have nv01 := v01.ne_zero L
  obtain ⟨d1, w1⟩ := ((PowerEquals.int L v00n (1)).add L v00).congr (b := (p + 1))
      (by push_cast; ring)
  obtain ⟨d2, w2⟩ := (v01.add L v00).congr (b := (n + p)) (by push_cast; ring)
  have d3 := v01.1
  have dv10 : P.powDefined (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerEquals P (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p)
      (P.pow (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) (p)) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L v10n (1)).add L v10).congr (b := (p + 1))
      (by push_cast; ring)
  have d5 := v10.1
  have g_c : c ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_d : d ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : (a + (b * (x) ^ 2)) = (c) * ((1 + ((d * x) * (c)⁻¹))) *
      (((a * (c)⁻¹) + ((b * x) * (d)⁻¹))) := by
    first | done | linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((c * d))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((a + (b * (x) ^ 2))) (p) (P.pow ((a + (b * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d6 := u00.1
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L u0n (1)).add L u00).congr (b := (p + 1))
      (by push_cast; ring)
  have k_c : c ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((b * (2 * x ^ 1 * 1))) * ((a + (b * (x) ^ 2)))⁻¹ = (((d * 1) * (c)⁻¹)) *
      ((1 + ((d * x) * (c)⁻¹)))⁻¹ + (((b * 1) * (d)⁻¹)) * (((a * (c)⁻¹) + ((b * x) * (d)⁻¹)))⁻¹ :=
      logDeriv_of_eq_const_mul_product (k := c) u0n v00n v10n (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) ((-1) * ((c * d))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((p + 1)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (b * (x) ^ 2)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w7 ⊢
    generalize (1 + ((d * x) * (c)⁻¹)) = v0b at *
    generalize ((a * (c)⁻¹) + ((b * x) * (d)⁻¹)) = v1b at *
    try simp only [w1, w2, w4, w7, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow v0b (n) = yv1 at *
    try generalize P.pow v1b (p) = yv2 at *
    try generalize P.pow u0b (p) = yv3 at *
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | (simp only [f0]; field_simp; done)
      | (simp only [f0]; field_simp; ring1)

theorem rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
      (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hx ⊢
  have hk1 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "c" := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q3.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting] at h
      exact h)
  have hk2 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "a" ∨ ¬∃ j : ℤ, env "n" = j := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q4.imp id fun h => h.imp (fun h => by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting] at h
      exact h) id
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + b * x ^ 2) p := by grind
  have hU : (PowerExtension.realWithHeads E).powDefined (c + d * x) n := by grind
  have k1 : a + b * x ^ 2 = c * ((1 + d * x * c⁻¹) * (a * c⁻¹ + b * x * d⁻¹)) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have k2 : c + d * x = c * (1 + d * x * c⁻¹) := by
    field_simp
  have k3 : (1 + d * x * c⁻¹) + c * a⁻¹ * (a * c⁻¹ + b * x * d⁻¹) = 2 := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have hn := powDefined_of_mul_of_int_or_pos_real (E := E) (p := n) hU q2 k2
  have hz : ∀ j : ℤ, p = j → (PowerExtension.realWithHeads E).powDefined (1 + d * x * c⁻¹) p ∧
      (PowerExtension.realWithHeads E).powDefined (a * c⁻¹ + b * x * d⁻¹) p := fun j hj => by
    have h0 := right_ne_zero_of_mul (k1 ▸ (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hQ)
    exact ⟨.inr ⟨left_ne_zero_of_mul h0, j, hj⟩, .inr ⟨right_ne_zero_of_mul h0, j, hj⟩⟩
  have hDV : (PowerExtension.realWithHeads E).powDefined (1 + d * x * c⁻¹) p ∧ (PowerExtension.realWithHeads E).powDefined
      (a * c⁻¹ + b * x * d⁻¹) p := by
    rcases hQ with h | ⟨-, j, hj⟩
    · rcases hk1 with ⟨j, hj⟩ | c0
      · exact hz j hj
      · rcases mul_pos_iff.1 ((mul_pos_iff_of_pos_left c0).1 (k1 ▸ h)) with ⟨u, v⟩ | ⟨u, v⟩
        · exact ⟨.inl u, .inl v⟩
        · rcases hk2 with ⟨j, hj⟩ | a0 | h2
          · exact hz j hj
          · have := mul_neg_of_pos_of_neg (mul_pos c0 (inv_pos.2 a0)) v
            linarith
          · rcases hU with h3 | ⟨-, h3⟩
            · have := mul_neg_of_pos_of_neg c0 u
              linarith
            · exact absurd h3 h2
    · exact hz j hj
  exact ⟨hn, hDV.1, hDV.2⟩

theorem rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "d") * ((env "c"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "b") * ((env "d"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "c"))⁻¹))).congr fun v => by
      slope_values [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting.heads]) rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting]))

/-- The integrand needs `a + b x² > 0`, and the result has an even root of `-a - b x²`. -/
theorem rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting_no_common_real_domain : rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting.NoCommonRealDomain rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, -⟩ := hO
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting])]; simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting])]; simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting])]; simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting]
  simp only [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting] at hF hR
  simp only [DefinedWithPowers, evalWithPowers, ha, hb, hx, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hR
  have h4 (k : ℤ) : (4 : ℝ)⁻¹ ≠ k := fun h => by
    have h1 : 0 < k := by exact_mod_cast h ▸ (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)
    have h2 : k < 1 := by exact_mod_cast h ▸ (by norm_num : (4 : ℝ)⁻¹ < (1 : ℝ))
    omega
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, h4] at hF hR
  linarith [hF.1, hR.1]

end OSR.Rubi
