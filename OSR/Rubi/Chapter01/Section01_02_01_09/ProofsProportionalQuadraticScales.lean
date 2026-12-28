module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_09.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_02_01_09.StatedRules001To020
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rewriting a scaled quadratic power without coefficient selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The printed scale `c/f` may be used whenever the bases are proportional or the removed power has order zero. -/
def rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewritingAtWrittenScale : CalculusRule := { rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting with
  id := "integration.rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewritingAtWrittenScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (a+b x+c x^2)^p (d+e x+f x^2)^q:1"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .or (.eq (.var "p") (.int 0)) (.eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)),
    .or (.eq (.var "p") (.int 0)) (.eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "e"))) (.int 0)),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewritingAtWrittenScale.heads : List HeadSemantics := rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting.heads

theorem rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewritingAtWrittenScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewritingAtWrittenScale.conditions rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewritingAtWrittenScale.body rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewritingAtWrittenScale.result rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewritingAtWrittenScale.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewritingAtWrittenScale, rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e,
      env "f" = f, env "q" = q at *
  obtain ⟨-, heq0, heq1, ho, hc, hf⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hc0 : c * f⁻¹ ≠ 0 := mul_ne_zero hc (inv_ne_zero hf)
  by_cases hp : p = 0
  · subst p
    simp only [zero_add]
    have hk0 := L.pow_zero_exponent hc0
    refine ⟨⟨H9, H11⟩, ⟨hf, hk0.1⟩, ?_⟩
    rw [hk0.2, (L.pow_zero_exponent (L.pow.ne_zero _ _ H10)).2]
    <;> ring
  have heq0 := heq0.resolve_left hp
  have heq1 := heq1.resolve_left hp
  have hs : a + b * x + c * x ^ 2 = (c * f⁻¹) * (d + e * x + f * x ^ 2) := by
    field_simp
    <;> linear_combination -heq0 + x * heq1
  have hk1 := L.scale (c * f⁻¹) (d + e * x + f * x ^ 2) p
    (ho.imp id And.right) (hs ▸ H10)
  have hp2 := L.alg.add (d + e * x + f * x ^ 2) p q hk1.2.1 H11
  refine ⟨⟨H9, hp2.1⟩, ⟨hf, hk1.1⟩, ?_⟩
  rw [hs, hk1.2.2, hp2.2]
  ring

theorem rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewritingAtWrittenScale_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewritingAtWrittenScale.heads rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewritingAtWrittenScale .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewritingAtWrittenScale.heads, rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_02_01_09Rule001PolynomialTimesTwoQuadraticPowersRewritingAtWrittenScale_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

/-- The proportionality argument does not require either base to vary with x. -/
def rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases : CalculusRule := { rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting with
  id := "integration.rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.9 P(x) (a+b x+c x^2)^p (d+e x+f x^2)^q:2"
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0),
    .or (.int (.var "p")) (.defined (.app1 .ln (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))))),
    .ne (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.int 0)] }

noncomputable def rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases.heads : List HeadSemantics := rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.heads

theorem rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases.conditions rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases.body F'
      [((.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
        (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases.conditions F' rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases.result rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  try simp only [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases] at hc hF hz ⊢
  slope_values [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" =
      p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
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

theorem rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases.heads rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases.heads, rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting.heads], fun E _ => rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  try simp only [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases] at hc hx ⊢
  slope_values [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting] at hc hx ⊢
  have hk : (∃ j : ℤ, (env "p" : ℝ) = j) ∨ 0 < env "a" * (env "d")⁻¹ := by
    obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
    exact q3.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      try simp only [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewritingIncludingConstantBases] at h
      slope_values [rubi01_02_01_09Rule002PolynomialTimesTwoQuadraticPowersRewriting] at h
      exact h)
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" =
      p, env "q" = q at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  have e0 : ((a + (b * x)) + (c * (x) ^ 2)) = (a * (d)⁻¹) * (((d + (e * x)) + (f * (x) ^ 2))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  exact powDefined_of_mul_of_int_or_pos_real (by grind) hk e0

end OSR.Rubi
