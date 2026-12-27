module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_09.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 1.2.1.9: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.conditions rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.body F'
      [((.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
        (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.conditions F' rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.result rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" =
      p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  have hz0 := hz
  have k0 : (a * (d)⁻¹ : 𝕜) ≠ 0 := by simp_all
  have kd : d ≠ 0 := fun h => k0 (by rw [h, inv_zero, mul_zero])
  have kn : a ≠ 0 := fun h => k0 (by rw [h, zero_mul])
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (a * (d)⁻¹) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : ((a + (b * x)) + (c * (x) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have h1 : P.powDefined ((a + (b * x)) + (c * (x) ^ 2)) p := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have c0 : a ≠ 0 := by simp_all
  have c1 : d ≠ 0 := by simp_all
  have e1 : (d) * ((a + (b * x)) + (c * (x) ^ 2)) = (a) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (rw [e0]; field_simp)
  obtain ⟨d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_proportional_pow_ratio_mul_pow (K := K) hj h1 hz0 c0 c1 e1
  have l := logarithmic_derivative_eq_of_proportional (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((e * 1) + (f * (2 * x ^ 1 * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  obtain ⟨g0, g0'⟩ := L.alg.add (((d + (e * x)) + (f * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (I.ext.fn "Px" [x]) * (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q))
      * h5

theorem rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.heads rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.heads], fun E _ => rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < env "a" * (env "d")⁻¹ := by
    obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
    exact q3.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" =
      p, env "q" = q at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5⟩ := hc
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (a * (d)⁻¹) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

theorem rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.conditions rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.body rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting] at hc'
  simp only [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting] at hv ⊢
      try grind,
      (hasNonzeroDerivativeNear_trinomial ((env "d")) (b := (env "e")) (c := (env "f")) (by
      slope_values [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting] at hc
      grind) t).congr fun v => by
      slope_values [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.heads rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.heads]) rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting]))

end OSR.Rubi
