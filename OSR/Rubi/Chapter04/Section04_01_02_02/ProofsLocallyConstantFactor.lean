module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules011To097
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.OffCutWeights

@[expose] public section

/-!
# Rubi section 4.1.2.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi04_01_02_02Rule010CosPowerOverTwoSqrtsOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule010CosPowerOverTwoSqrtsOfLinearInSinRewriting.conditions rubi04_01_02_02Rule010CosPowerOverTwoSqrtsOfLinearInSinRewriting.body rubi04_01_02_02Rule010CosPowerOverTwoSqrtsOfLinearInSinRewriting.result rubi04_01_02_02Rule010CosPowerOverTwoSqrtsOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_02_02Rule010CosPowerOverTwoSqrtsOfLinearInSinRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "p" = p at *
  obtain ⟨hp, ⟨h1, h2⟩, h3⟩ := hF
  have s := L.fn.sq (e + f * x)
  have r1 := L.root_sq _ h1
  have r2 := L.root_sq _ h2
  have w0 := L.pow.ne_zero _ _ hp
  have h4 := L.pow_sub_one (p := p) w0
  have h5 := (L.powDefined_sub_one_iff (p := p)).2 hp
  have n1 := L.ne_zero_of_root_ne_zero h1 (left_ne_zero_of_mul h3)
  have n2 := L.ne_zero_of_root_ne_zero h2 (right_ne_zero_of_mul h3)
  have k : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * I.cos (e + f * x) ^ 2 := by grind
  have l := logDeriv_eq_half_sum_of_conjugate_product (s' := I.cos (e + f * x) * f) (w' := -I.sin (e + f * x) * f)
    (b := b) (d := d) n1 n2 (right_ne_zero_of_mul w0) k (by grind)
  have c0 := right_ne_zero_of_mul w0
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi04_01_02_02Rule010CosPowerOverTwoSqrtsOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule010CosPowerOverTwoSqrtsOfLinearInSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule010CosPowerOverTwoSqrtsOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.real)

theorem rubi04_01_02_02Rule010CosPowerOverTwoSqrtsOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule010CosPowerOverTwoSqrtsOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule010CosPowerOverTwoSqrtsOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complex)

theorem rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting.result rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  have s := L.fn.sq (e + f * x)
  obtain ⟨q1, q2, q3, q4, ⟨_, j, hj⟩, hc⟩ := hc
  obtain ⟨⟨hp, h1⟩, h2'⟩ := hF
  have h2 : P.powDefined (c + d * I.sin (e + f * x)) m := by
    have := L.powDefined_add_one_iff.2 h2'
    rwa [show n + 1 = m by linear_combination -q4] at this
  have h7 := L.pow_add_one (p := n) (L.pow.ne_zero _ _ h2)
  rw [show n + 1 = m by linear_combination -q4] at h7
  have W0 := L.pow.ne_zero _ _ hp
  have g0 := left_ne_zero_of_mul W0
  have c0' := right_ne_zero_of_mul W0
  have h8 : P.powDefined (g * I.cos (e + f * x)) (2 * m) := by
    have := L.powDefined_add_one_iff.2 (L.pow_neg_defined hp)
    rwa [show -p + 1 = 2 * m by linear_combination -q3] at this
  have h9 : P.pow (g * I.cos (e + f * x)) (2 * m) =
      (P.pow (g * I.cos (e + f * x)) p)⁻¹ * (g * I.cos (e + f * x)) := by
    have := L.pow_add_one (p := -p) W0
    rwa [show -p + 1 = 2 * m by linear_combination -q3, L.pow_neg hp] at this
  have h10 : P.powDefined (g * I.cos (e + f * x)) (2 * m + p) ∧
      P.pow (g * I.cos (e + f * x)) (2 * m + p) = g * I.cos (e + f * x) := by
    rw [show 2 * m + p = ((1 : ℤ) : 𝕜) by push_cast; linear_combination q3]
    exact ⟨L.pow.int_defined _ _ W0, by rw [L.pow.pow_int, zpow_one]⟩
  have h3 : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * I.cos (e + f * x) ^ 2 := by grind
  have h3' : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * (g ^ 2)⁻¹ * (g * I.cos (e + f * x)) ^ 2 := by rw [h3]; field_simp
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, h4⟩ := L.conjugate_pow_mul_eq_of_product_eq_square (K := K) hj h1 h2 (fun _ => h8)
    (by grind) h3'
  have l := logDeriv_eq_half_sum_of_conjugate_product (s' := I.cos (e + f * x) * f) (w' := -I.sin (e + f * x) * f)
    (b := b) (d := d) u0 v0 c0' h3 (by grind)
  have g3 := zpow_ne_zero j g0
  rw [mul_zpow, mul_zpow, inv_zpow, ← zpow_natCast, zpow_comm, zpow_natCast] at h4
  have a1 := L.pow.pow_int a j
  have a2 := L.pow.pow_int c j
  have a3 := L.pow.int_defined a j (by grind)
  have a4 := L.pow.int_defined c j (by grind)
  have a5 := L.pow_two_mul_int (u := g) j
  have a6 := (L.powDefined_two_mul_int_iff_ne_zero (u := g) j).2 g0
  rw [← hj] at a1 a2 a3 a4 a5 a6
  have a7 := L.alg.ne_zero _ _ d4
  have a8 := L.alg.ne_zero _ _ hp
  clear s q1 q2 h3 h3'
  have b1 := mul_inv_cancel₀ a7
  have b2 := mul_inv_cancel₀ a8
  have b3 := mul_inv_cancel₀ v0
  refine ⟨by grind, by grind, by grind, ?_⟩
  rw [h9] at h4
  rw [a1, a2, a5, h10.2, mul_inv]
  generalize P.pow (g * I.cos (e + f * x)) p = X1 at *
  generalize P.pow (g * I.cos (e + f * x)) (2 * (m + -1 * K)) = X2 at *
  generalize P.pow (a + b * I.sin (e + f * x)) (m + -1 * K) = X3 at *
  generalize P.pow (c + d * I.sin (e + f * x)) (m + -1 * K) = X4 at *
  generalize P.pow (a + b * I.sin (e + f * x)) m = X5 at *
  generalize P.pow (c + d * I.sin (e + f * x)) m = X6 at *
  generalize g * I.cos (e + f * x) = W at *
  have k1 : a ^ j * c ^ j * ((g ^ j) ^ 2)⁻¹ * (X3 * X4) * W = X5 * X6 * X2 * X1 := by
    linear_combination X1 * h4 - a ^ j * c ^ j * ((g ^ j) ^ 2)⁻¹ * (X3 * X4) * W * b2
  rw [h7] at k1
  linear_combination X2⁻¹ * (c + d * I.sin (e + f * x))⁻¹ * k1 +
    X5 * P.pow (c + d * I.sin (e + f * x)) n * X1 * (X2 * X2⁻¹ * b3 + b1)

theorem rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting.heads rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting.heads], fun E _ => rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting.heads rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting.heads], fun E _ => rubi04_01_02_02Rule011CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting.result rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "p" = p at *
  generalize I.ext.fn "k" [m] = K at *
  have s := L.fn.sq (e + f * x)
  obtain ⟨q1, q2, q3, ⟨_, j, hj⟩, hc⟩ := hc
  obtain ⟨⟨hp, h1⟩, h2⟩ := hF
  have W0 := L.pow.ne_zero _ _ hp
  have g0 := left_ne_zero_of_mul W0
  have c0' := right_ne_zero_of_mul W0
  have h8 : P.powDefined (g * I.cos (e + f * x)) (2 * m) := by
    have := L.powDefined_sub_one_iff.2 (L.pow_neg_defined hp)
    rwa [show -p + -1 = 2 * m by linear_combination -q3] at this
  have h9 : P.pow (g * I.cos (e + f * x)) (2 * m) =
      (P.pow (g * I.cos (e + f * x)) p)⁻¹ * (g * I.cos (e + f * x))⁻¹ := by
    have := L.pow_sub_one (p := -p) W0
    rwa [show -p + -1 = 2 * m by linear_combination -q3, L.pow_neg hp] at this
  have h10 : P.powDefined (g * I.cos (e + f * x)) (2 * m + p) ∧
      P.pow (g * I.cos (e + f * x)) (2 * m + p) = (g * I.cos (e + f * x))⁻¹ := by
    rw [show 2 * m + p = ((-1 : ℤ) : 𝕜) by push_cast; linear_combination q3]
    exact ⟨L.pow.int_defined _ _ W0, by rw [L.pow.pow_int, zpow_neg_one]⟩
  have h3 : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * I.cos (e + f * x) ^ 2 := by grind
  have h3' : (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) =
      a * c * (g ^ 2)⁻¹ * (g * I.cos (e + f * x)) ^ 2 := by rw [h3]; field_simp
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, h4⟩ := L.conjugate_pow_mul_eq_of_product_eq_square (K := K) hj h1 h2 (fun _ => h8)
    (by grind) h3'
  have l := logDeriv_eq_half_sum_of_conjugate_product (s' := I.cos (e + f * x) * f) (w' := -I.sin (e + f * x) * f)
    (b := b) (d := d) u0 v0 c0' h3 (by grind)
  have g3 := zpow_ne_zero j g0
  rw [mul_zpow, mul_zpow, inv_zpow, ← zpow_natCast, zpow_comm, zpow_natCast] at h4
  have a1 := L.pow.pow_int a j
  have a2 := L.pow.pow_int c j
  have a3 := L.pow.int_defined a j (by grind)
  have a4 := L.pow.int_defined c j (by grind)
  have a5 := L.pow_two_mul_int (u := g) j
  have a6 := (L.powDefined_two_mul_int_iff_ne_zero (u := g) j).2 g0
  rw [← hj] at a1 a2 a3 a4 a5 a6
  have a7 := L.alg.ne_zero _ _ d4
  have a8 := L.alg.ne_zero _ _ hp
  clear s q1 q2 h3 h3'
  have b1 := mul_inv_cancel₀ a7
  have b2 := mul_inv_cancel₀ a8
  have b3 := mul_inv_cancel₀ v0
  refine ⟨by grind, by grind, by grind, ?_⟩
  rw [h9] at h4
  rw [a1, a2, a5, h10.2, mul_inv]
  generalize P.pow (g * I.cos (e + f * x)) p = X1 at *
  generalize P.pow (g * I.cos (e + f * x)) (2 * (m + -1 * K)) = X2 at *
  generalize P.pow (a + b * I.sin (e + f * x)) (m + -1 * K) = X3 at *
  generalize P.pow (c + d * I.sin (e + f * x)) (m + -1 * K) = X4 at *
  generalize P.pow (a + b * I.sin (e + f * x)) m = X5 at *
  generalize P.pow (c + d * I.sin (e + f * x)) m = X6 at *
  generalize g * I.cos (e + f * x) = W at *
  have k1 : a ^ j * c ^ j * ((g ^ j) ^ 2)⁻¹ * (X3 * X4) * W⁻¹ = X5 * X6 * X2 * X1 := by
    linear_combination X1 * h4 - a ^ j * c ^ j * ((g ^ j) ^ 2)⁻¹ * (X3 * X4) * W⁻¹ * b2
  linear_combination X2⁻¹ * k1 + X5 * X6 * X1 * b1

theorem rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting.heads rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting.heads], fun E _ => rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting.heads rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting.heads], fun E _ => rubi04_01_02_02Rule015CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting.conditions rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting.body F'
      [((.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting.conditions F' rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting.result
      rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
      "osrIntegral1" = osrIntegral1 at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (d : 𝕜) ≠ 0 := by simp_all
  have e0 : (d * I.sin ((e + (f * x)))) = (d) * (I.sin ((e + (f * x)))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (d * I.sin ((e + (f * x)))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((d * I.sin ((e + (f * x))))) 2 := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root (I.sin ((e + (f * x)))) 2 * (I.root ((d * I.sin ((e + (f * x))))) 2)⁻¹ *
      (I.root (I.sin ((e + (f * x)))) 2)⁻¹ = (I.root ((d * I.sin ((e + (f * x))))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (d * (I.cos (e + (f * x)) * (f * 1))))
      (v' := (I.cos (e + (f * x)) * (f * 1))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (I.root ((g * I.cos ((e + (f * x))))) 2) *
            ((a + (b * I.sin ((e + (f * x))))))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (I.root ((g * I.cos ((e + (f * x))))) 2) *
            ((a + (b * I.sin ((e + (f * x))))))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (I.root ((g * I.cos ((e + (f * x))))) 2) *
            ((a + (b * I.sin ((e + (f * x))))))⁻¹ * h5)

theorem rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting.heads rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting .real :=
    by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting.heads], fun E _ => rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting_holds_of_laws
      (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "d" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
      "osrIntegral1" = osrIntegral1 at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (d * (FieldInterpretation.real.withHeadInterpretation E).sin ((e + (f * x)))) = (d) *
      ((FieldInterpretation.real.withHeadInterpretation E).sin ((e + (f * x)))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (d * (FieldInterpretation.real.withHeadInterpretation E).sin ((e + (f * x)))) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind)
      (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
    "x"
    rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting.conditions rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting.body rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting] at hc'
  simp only [rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting] at hv ⊢,
      ((hasNonzeroDerivativeNear_sin ((env "e")) (b := (env "f")) (by simp_all) t).const_add (0)).congr fun v => by
      slope_values [rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting.heads rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting
    .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting.heads]) rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi04_01_02_02Rule076SqrtCosOverProductOfSqrtSinAndLinearInSinRewriting]))

theorem rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting.conditions rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))),
        (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting.conditions F' rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting.result
      rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
      "osrIntegral1" = osrIntegral1 at *
  obtain ⟨q1, q2, q3⟩ := hc
  have hz0 := hz
  have k0 : (g : 𝕜) ≠ 0 := by simp_all
  have e0 : (g * I.cos ((e + (f * x)))) = (g) * (I.cos ((e + (f * x)))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (g * I.cos ((e + (f * x)))) ≠ 0 := fun h => mul_ne_zero k0 v0 (e0.symm.trans h)
  have ru : I.rootDefined ((g * I.cos ((e + (f * x))))) 2 := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root (I.cos ((e + (f * x)))) 2 * (I.root ((g * I.cos ((e + (f * x))))) 2)⁻¹ *
      (I.root (I.cos ((e + (f * x)))) 2)⁻¹ = (I.root ((g * I.cos ((e + (f * x))))) 2)⁻¹ := by
    rw [mul_right_comm, mul_inv_cancel₀ rv0, one_mul]
  have l := logarithmic_derivative_eq_of_proportional (u' := (g * (-I.sin (e + (f * x)) * (f * 1))))
      (v' := (-I.sin (e + (f * x)) * (f * 1))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (-2⁻¹) * l
  · first
      | linear_combination (I.root ((d * I.sin ((e + (f * x))))) 2) *
            ((a + (b * I.sin ((e + (f * x))))))⁻¹ * h5
      | linear_combination (norm := (ring_nf; done)) (I.root ((d * I.sin ((e + (f * x))))) 2) *
            ((a + (b * I.sin ((e + (f * x))))))⁻¹ * h5
      | (simp only [mul_inv]; linear_combination (I.root ((d * I.sin ((e + (f * x))))) 2) *
            ((a + (b * I.sin ((e + (f * x))))))⁻¹ * h5)

theorem rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting.heads rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting .real :=
    by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting.heads], fun E _ => rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting_holds_of_laws
      (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, ((2)⁻¹ : ℝ) = j) ∨ 0 < env "g" := by
    obtain ⟨q1, q2, q3⟩ := hc
    exact .inr (by
      have h := exprValue_pos_of_ln_defined_real q1
      slope_values [rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
      "osrIntegral1" = osrIntegral1 at *
  obtain ⟨q1, q2, q3⟩ := hc
  have e0 : (g * (FieldInterpretation.real.withHeadInterpretation E).cos ((e + (f * x)))) = (g) *
      ((FieldInterpretation.real.withHeadInterpretation E).cos ((e + (f * x)))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have u0 : (g * (FieldInterpretation.real.withHeadInterpretation E).cos ((e + (f * x)))) ≠ 0 := L.ne_zero_of_root_ne_zero (by grind)
      (by grind)
  exact powDefined_of_mul_of_int_or_pos_real (L.root_pow _ _ (by grind) u0) hk e0

theorem rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
    "x"
    rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting.conditions rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting.body rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting] at hc'
  simp only [rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting] at hv ⊢,
      ((hasNonzeroDerivativeNear_cos ((env "e")) (b := (env "f")) (by simp_all) t).const_add (0)).congr fun v => by
      slope_values [rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting.heads rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting
    .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting.heads]) rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi04_01_02_02Rule078SqrtSinOverProductOfSqrtCosAndLinearInSinRewriting]))

theorem rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting.body F'
      [((.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e")
        (.app2 .mul (.var "f") (.var "x"))))), (.app2 .mul (.int 2) (.var "m"))),
        ((.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin
        (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting.conditions F' rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting.result rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" =
      g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨k0, j, hj⟩, q1, q2, f0, g0, a0, b0, c0, d0⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨⟨hp, h1⟩, h2⟩ := hF
  generalize I.ext.fn "k" [m] = K at *
  subst hj
  have s := L.fn.sq (e + f * x)
  have q3 : a * c + b * d = 0 := mul_left_cancel₀ a0 (by linear_combination c * q2 + b * q1)
  have eq : (a + b * (I.sin (e + f * x))) * (c + d * (I.sin (e + f * x))) = a * c *
      (I.cos (e + f * x)) ^ 2 := by
    linear_combination (I.sin (e + f * x)) * q1 + (I.sin (e + f * x)) ^ 2 * q3 - a * c * s
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, e1⟩ := L.conjugate_pow_mul_eq_of_product_eq_square (K := (j : 𝕜)) rfl h1 z2
    (w := g * (I.cos (e + f * x))) (c := a * c * (g ^ 2)⁻¹) (fun _ => z1) (by simp [*]) (by
      first | exact eq | (rw [eq]; field_simp))
  have w1 : (I.cos (e + f * x)) ≠ 0 := by simp_all
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * (j : 𝕜)) u0 v0 eq.symm (u' := b * ((I.cos (e + f * x)) * f))
    (v' := d * ((I.cos (e + f * x)) * f)) (z' := a * c *
      (2 * (I.cos (e + f * x)) * (-(I.sin (e + f * x)) * f))) (by
      linear_combination -(I.cos (e + f * x)) * f * q1 - 2 * (I.cos (e + f * x)) *
        (I.sin (e + f * x)) * f * q3)
  have l2 : a * c * (2 * (I.cos (e + f * x)) * (-(I.sin (e + f * x)) * f)) *
      (a * c * (I.cos (e + f * x)) ^ 2)⁻¹ =
      2 * (-(I.sin (e + f * x)) * f * ((I.cos (e + f * x)))⁻¹) := by field_simp
  rw [l2] at l
  obtain ⟨d5, e2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (n + -1 * m) h2 z2 (by push_cast; ring)
  have i1 := L.pow.int_defined a j a0
  have i2 := L.pow.int_defined c j c0
  have n1 := L.alg.ne_zero _ _ d4
  have n2 := L.alg.ne_zero _ _ z2
  obtain ⟨d6, e3⟩ := L.alg.add _ _ _ z1 hp
  have i3 := L.pow.int_defined g (2 * j) g0
  have e4 := L.pow.pow_int g (2 * j)
  rw [mul_comm 2 j, zpow_mul] at e4
  push_cast at i3 e4
  rw [mul_comm (j : 𝕜) 2] at e4
  have g1 := zpow_ne_zero j g0
  have e5 : (g ^ j) ^ (2 : ℤ) = (g ^ j) ^ 2 := by norm_cast
  have e6 : (g ^ 2) ^ j = (g ^ j) ^ 2 := by
    rw [← zpow_natCast, ← zpow_natCast, zpow_comm]
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  rw [mul_zpow, mul_zpow, inv_zpow, e6] at e1
  rw [e2, e3, e4, e5, L.pow.pow_int, L.pow.pow_int]
  simp only [zpow_neg, zpow_one, zpow_zero, mul_one]
  generalize P.pow (g * (I.cos (e + f * x))) (2 * (m + -1 * (j : 𝕜))) = X1 at *
  generalize P.pow (g * (I.cos (e + f * x))) (2 * m) = X2 at *
  generalize P.pow (c + d * (I.sin (e + f * x))) (m + -1 * (j : 𝕜)) = X3 at *
  generalize P.pow (c + d * (I.sin (e + f * x))) m = X4 at *
  generalize P.pow (c + d * (I.sin (e + f * x))) n = X5 at *
  generalize P.pow (a + b * (I.sin (e + f * x))) (m + -1 * (j : 𝕜)) = X6 at *
  generalize P.pow (a + b * (I.sin (e + f * x))) m = X7 at *
  generalize P.pow (g * (I.cos (e + f * x))) p = X8 at *
  field_simp
  field_simp at e1
  linear_combination X5 * X8 * e1

theorem rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting.conditions rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting] at hc'
  simp only [rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "g")) (by grind)).const_add (0)).congr fun v => by
      slope_values [rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul
        (c := (env "d")) (by grind)).const_add ((env "c"))).congr fun v => by
      slope_values [rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting.heads rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting.heads]) rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_02Rule021CosPowerTimesTwoPowersOfLinearInSinRewriting]))

end OSR.Rubi
