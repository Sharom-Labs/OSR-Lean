module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.1.3.7: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a1") (.var "a2"))
        (.app2 .mul (.app2 .mul (.var "b1") (.var "b2"))
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting.conditions F' rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting.result rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a1" = a1', env "a2" = a2', env "b1" = b1', env "b2" = b2', env "n" = n, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  have hU : P.powDefined (a1' + b1' * P.pow x n) p := by grind
  have hW : P.powDefined (a2' + b2' * P.pow x n) p := by grind
  have hV : P.powDefined (a1' * a2' + b1' * b2' * P.pow x (2 * n)) p := hz
  have dx : P.powDefined x n := by grind
  have hX := L.pow_two_mul dx
  have dxx := (L.alg.mul_int x n 2 dx).1
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at dxx
  obtain ⟨dx1, -⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (n + -1) dx dx (by push_cast; ring)
  have hy := (L.alg.add x (n + -1) n dx1 dx).2
  rw [show n + -1 + n = 2 * n + -1 by ring] at hy
  have ev : a1' * a2' + b1' * b2' * P.pow x (2 * n) = 1 * (a1' + b1' * P.pow x n) *
      (a2' + b2' * P.pow x n) := by
    rw [hX]
    linear_combination -P.pow x n * q2
  have u0 := L.pow.ne_zero _ _ hU
  have w0 := L.pow.ne_zero _ _ hW
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hW hW (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hV hV (by push_cast; ring)
  have ej : (a1' * a2' + b1' * b2' * P.pow x (2 * n)) ^ j = (a1' + b1' * P.pow x n) ^ j *
      (a2' + b2' * P.pow x n) ^ j := by
    rw [ev, one_mul, mul_zpow]
  have n1 := L.pow_ne hV
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [hy]
    have s := logDeriv_of_eq_const_mul_product (u' := b1' * b2' * (2 * n * (P.pow x (n + -1) * P.pow x n)))
      (v' := b1' * (n * P.pow x (n + -1))) (w' := b2' * (n * P.pow x (n + -1))) v0 u0 w0 ev (by
      linear_combination -(n * P.pow x (n + -1)) * q2)
    linear_combination -(p + -1 * j) * s
  · rw [g1, g2, g3]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    have n2 := zpow_ne_zero j u0
    have n3 := zpow_ne_zero j w0
    generalize P.pow (a1' * a2' + b1' * b2' * P.pow x (2 * n)) p = y1 at *
    generalize (a1' + b1' * P.pow x n) ^ j = y2 at *
    generalize (a2' + b2' * P.pow x n) ^ j = y3 at *
    field_simp

theorem rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting.heads rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting.heads], fun E _ => rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting] at hc hx ⊢
  generalize env "a1" = a1', env "a2" = a2', env "b1" = b1', env "b2" = b2', env "n" = n, env "p" =
      p at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have dx : (PowerExtension.realWithHeads E).powDefined x n := by grind
  have hX := (InterpretationLaws.realWithHeads E).pow_two_mul dx
  have ev : a1' * a2' + b1' * b2' * (PowerExtension.realWithHeads E).pow x (2 * n) =
      (a1' + b1' * (PowerExtension.realWithHeads E).pow x n) * (a2' + b2' * (PowerExtension.realWithHeads E).pow x n) :=
      by
    rw [hX]
    linear_combination -(PowerExtension.realWithHeads E).pow x n * q2
  rw [ev]
  exact powDefined_mul_real (E := E) (show (PowerExtension.realWithHeads E).powDefined
      (a1' + b1' * (PowerExtension.realWithHeads E).pow x n) p by grind)
    (show (PowerExtension.realWithHeads E).powDefined (a2' + b2' * (PowerExtension.realWithHeads E).pow x n) p by grind)

theorem rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting.body rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have hn : ∀ᶠ v in nhds t, (PowerExtension.complexWithHeads E).powDefined v (env "n") := hF.mono fun v hv =>
      by
    slope_values [rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting] at hv
    grind
  exact ⟨(hF.and hn).mono fun v hv => by
      obtain ⟨hv, h1⟩ := hv
      have h2 := (InterpretationLaws.complexWithHeads E).pow_two_mul h1
      have h3 := ((InterpretationLaws.complexWithHeads E).alg.mul_int v _ 2 h1).1
      rw [show env "n" * ((2 : ℤ) : ℂ) = 2 * env "n" by push_cast; ring] at h3
      slope_values [rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting] at hv ⊢
      grind,
      (hasNonzeroDerivativeNear_power_trinomial (E := E) (n := env "n") (env "a1" * env "a2") (b := 0)
        (c := env "b1" * env "b2")
        (by simp_all) (.inr (by grind)) hn).congr fun v => by
      slope_values [rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting.heads rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting.heads]) rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_03_07Rule049PolynomialTimesTwoBinomialPowersRewriting]))

end OSR.Rubi
