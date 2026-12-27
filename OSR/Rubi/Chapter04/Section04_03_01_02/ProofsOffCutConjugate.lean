module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedOffCutConjugate
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Rubi section 4.3.1.2: the conjugate a - b tan(e + f x), off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.conditions rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.body F' [((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.conditions F' rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.result rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, ⟨hk, j, hj⟩, b0, f0⟩ := hc
  obtain ⟨⟨hs, hm⟩, ht, hn⟩ := hF
  have a0 : a ≠ 0 := by
    rintro rfl
    exact b0 ((pow_eq_zero_iff two_ne_zero).1 (by linear_combination h1))
  have D0 := L.pow.ne_zero _ _ hm
  have d0 := left_ne_zero_of_mul D0
  have s0 := right_ne_zero_of_mul D0
  have A0 := L.pow.ne_zero _ _ hn
  have B0 := L.pow.ne_zero _ _ hz
  have q : I.fn .sec (e + f * x) ^ 2 = 1 + I.tan (e + f * x) ^ 2 := by
    have c0 := L.fn.tan_ne _ ht
    rw [L.fn.sec_eq, L.fn.tan_eq]
    have := L.fn.sq (e + f * x)
    field_simp
    linear_combination -this
  simp only [hj]
  have r1 : n + -1 * (j : 𝕜) = n + ((-j : ℤ) : 𝕜) := by push_cast; ring
  have r2 : 2 * (n + ((-j : ℤ) : 𝕜)) = m * ((-1 : ℤ) : 𝕜) + ((-(2 * j) : ℤ) : 𝕜) := by push_cast; linear_combination 2 * h2
  have r3 : 2 * (j : 𝕜) = ((2 * j : ℤ) : 𝕜) := by push_cast; ring
  rw [r1, r2, r3]
  obtain ⟨m1, m2⟩ := L.alg.mul_int _ _ (-1) hm
  have FT := FunctionHasDerivativeAt.tan L.fn ht rfl
  refine ⟨⟨⟨ht, hz⟩, L.alg.ne_zero _ _ hz⟩,
    ⟨⟨⟨⟨⟨a0, d0⟩, hk, L.pow.int_defined _ _ (mul_ne_zero a0 (inv_ne_zero d0))⟩, ⟨ht, A0, FT⟩, hk, L.pow.shift_defined _ _ _ hn⟩, ⟨ht, B0, FT⟩, hk,
      L.pow.shift_defined _ _ _ hz⟩, ⟨d0, hs, s0, FunctionHasDerivativeAt.sec L.fn hs rfl⟩, hk, L.pow.shift_defined _ _ _ m1⟩, ?_, ?_⟩
  · rw [← r2]
    generalize n + ((-j : ℤ) : 𝕜) = r
    generalize I.fn .sec (e + f * x) = u at *
    generalize I.tan (e + f * x) = v at *
    obtain ⟨A, hA⟩ : ∃ A, A = a + b * v := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = a + -1 * b * v := ⟨_, rfl⟩
    rw [← hA] at A0 ⊢
    rw [← hB] at B0 ⊢
    linear_combination (norm := (field_simp; ring)) (-2 * r * f * v / (A * B)) * h1 - (r * f * (b * (1 + v ^ 2) + 2 * v * (a - b * v)) / (A * B)) * hA -
      (r * f * (-(b * (1 + v ^ 2)) + 2 * v * A) / (A * B)) * hB
  · rw [L.pow.pow_add_int _ _ _ A0, L.pow.pow_add_int _ _ _ B0, L.pow.pow_add_int _ _ _ D0, m2, L.pow.pow_int]
    have key : (a * d⁻¹) ^ (2 * j) * (a + b * I.tan (e + f * x)) ^ (-j) * (a + -1 * b * I.tan (e + f * x)) ^ (-j) = (d * I.fn .sec (e + f * x)) ^ (-(2 * j)) := by
      have hAB : (a + b * I.tan (e + f * x)) * (a + -1 * b * I.tan (e + f * x)) = (a * d⁻¹) ^ 2 * (d * I.fn .sec (e + f * x)) ^ 2 := by
        rw [mul_pow d, q]
        linear_combination (norm := (field_simp; ring)) (-I.tan (e + f * x) ^ 2) * h1
      have X0 := mul_ne_zero a0 (inv_ne_zero d0)
      generalize a * d⁻¹ = X at *
      generalize (d * I.fn .sec (e + f * x)) = Y at *
      rw [mul_assoc, ← mul_zpow, hAB, zpow_neg, zpow_neg, zpow_mul, zpow_mul, mul_zpow (X ^ (2 : ℕ)), zpow_ofNat, zpow_ofNat, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (zpow_ne_zero j (pow_ne_zero 2 X0)), one_mul]
    have z1 := zpow_ne_zero (2 * j) (mul_ne_zero a0 (inv_ne_zero d0))
    have z2 := zpow_ne_zero (-j) A0
    have z3 := zpow_ne_zero (-j) B0
    have p1 := L.alg.ne_zero _ _ hm
    have p2 := L.alg.ne_zero _ _ hz
    rw [← key, zpow_neg_one]
    generalize (a * d⁻¹) ^ (2 * j) = Z1 at *
    generalize (a + b * I.tan (e + f * x)) ^ (-j) = Z2 at *
    generalize (a + -1 * b * I.tan (e + f * x)) ^ (-j) = Z3 at *
    generalize P.pow (a + b * I.tan (e + f * x)) n = pA at *
    generalize P.pow (a + -1 * b * I.tan (e + f * x)) n = pB at *
    generalize P.pow (d * I.fn .sec (e + f * x)) m = pD at *
    field_simp

theorem rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.conditions rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.body rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts] at hc hF
  obtain rfl := List.mem_singleton.1 he
  have hd := hF.mono fun v hv => (show (FieldInterpretation.complex.withHeadInterpretation E).tanDefined (env "e" + env "f" * v) by tauto)
  exact ⟨hd.mono fun v hv => by slope_values [rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts]; tauto,
    (((hasNonzeroDerivativeNear_tangent (E := E) (a := env "e") (show env "f" ≠ 0 by tauto) hd).const_mul (show -1 * env "b" ≠ 0 from mul_ne_zero (by norm_num) (by tauto))).const_add (env "a")).congr fun v => by slope_values [rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts]⟩

theorem rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.heads rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts.heads]) rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_03_01_02Rule007SecPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts]))

end OSR.Rubi
