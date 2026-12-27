module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_06.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.1.1.6: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting.conditions rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2)))), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting.conditions F' rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting.result rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [m] = K1 at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  obtain rfl := q3
  have hU : P.powDefined (a + b * x) m := by grind
  have hW : P.powDefined (c + d * x) m := by grind
  have hV : P.powDefined (a * c + b * d * x ^ 2) m := hz
  have ev : a * c + b * d * x ^ 2 = 1 * (a + b * x) * (c + d * x) := by
    linear_combination -x * q2
  have u0 := L.pow.ne_zero _ _ hU
  have w0 := L.pow.ne_zero _ _ hW
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * j) hW hW (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (m + -1 * j) hV hV (by push_cast; ring)
  have ej : (a * c + b * d * x ^ 2) ^ j = (a + b * x) ^ j * (c + d * x) ^ j := by
    rw [ev, one_mul, mul_zpow]
  have n1 := L.pow_ne hV
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have s := logDeriv_of_eq_const_mul_product (u' := b * d * (2 * x ^ 1)) (v' := b) (w' := d) v0 u0 w0 ev (by
      linear_combination -q2)
    linear_combination -(m + -1 * j) * s
  · rw [g1, g2, g3]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    have n2 := zpow_ne_zero j u0
    have n3 := zpow_ne_zero j w0
    generalize P.pow (a * c + b * d * x ^ 2) m = y1 at *
    generalize (a + b * x) ^ j = y2 at *
    generalize (c + d * x) ^ j = y3 at *
    field_simp

theorem rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting.heads rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting.heads], fun E _ => rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain rfl := q3
  have ev : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by
    linear_combination -x * q2
  rw [ev]
  exact powDefined_mul_real (E := E) (show (PowerExtension.realWithHeads E).powDefined (a + b * x) m by grind)
    (show (PowerExtension.realWithHeads E).powDefined (c + d * x) m by grind)

theorem rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting.conditions rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting.body rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting] at hc'
  simp only [rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.sq t).const_mul (c := ((env "b") * (env "d"))) (by grind)).const_add
        (((env "a") * (env "c")))).congr fun v => by
      slope_values [rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting.heads rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting.heads]) rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting]))

end OSR.Rubi
