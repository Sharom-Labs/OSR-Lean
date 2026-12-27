module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.StatedRules001To015
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.3.2 #2, with e (b^2 - 4 a c) a^(-1) + 8 a d e b^(-1) ≥ 0. -/
def rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "e") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ge (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 0)]
  priority := 203078
  description := "RUBI 1.3.2 #2"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:2" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#2"

/-- The heads `rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate.heads : List HeadSemantics := rubi01_03_02Rule002PolynomialTimesQuarticPowerRewriting.heads

theorem rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate.conditions rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate.body rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate.result rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, ⟨H6, H7⟩, Hg1⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = b ^ 2 * e / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hn2 : b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4 ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show b ^ 2 * e / d ^ 2 + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b
        * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4)
        * (1 / d ^ 2) by (field_simp), h, zero_mul])
  have hz1 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := b ^ 2 * e / d ^ 2 + b * x + c * x ^ 2 + d * x ^ 3 + e
      * x ^ 4) (e := (k1 : 𝕜)) (r := (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3
      * x ^ 3 + d ^ 2 * e * x ^ 4) ^ k1 * ((d ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show b ^ 2 * e / d ^ 2 + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b
          * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4)
          * d ^ (-2 : ℤ) by (field_simp), mul_zpow, ← zpow_mul d,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H5)
      (by ring) (rfl)
  have hq_1 : d * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
      * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 ^ 2 = 8 * b * e ^ 2 - 4 * c * d
      * e + d ^ 3 := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)]; field_simp; ring
  have hn3 : 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2
      * e * x ^ 4) ≠ 0 := by
    rw [show 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2
        * e * x ^ 4) = 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3
        * x ^ 3 + d ^ 2 * e * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (hn2)
  have hn4 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e * (b ^ 2 + -1 * 4
      * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e
        * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
        * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn5 : b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
      * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
        * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 = ((2
        * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
        * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
        * b⁻¹) 2)) / (2 * d * e) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring)]
    exact div_ne_zero (hn4) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5))
  have hz2 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2)
      * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
      * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x
      * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹
      * (e ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
          * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 = (2
          * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
          * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) * d ^ (-1 : ℤ)
          * e ^ (-1 : ℤ) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  have hn6 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e * (b ^ 2 + -1 * 4
      * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e
        * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
        * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn7 : b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
      * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
        * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 = ((2
        * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
        * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
        * b⁻¹) 2)) / (2 * d * e) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring)]
    exact div_ne_zero (hn6) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5))
  have hp4 := L.pow_eq_of_zpow_eq (v := b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
      * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
      * e)⁻¹ * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d
      * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹
      * (e ^ k1)⁻¹) k1 (hn7)
      (by ring) (by
      rw [show b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c)
          * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
          * x + x ^ 2 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e
          * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
          * e / d ^ 2) * d * e * b⁻¹) 2) * (2 : 𝕜) ^ (-1 : ℤ) * d ^ (-1 : ℤ)
          * e ^ (-1 : ℤ) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H8, ⟨H4, ⟨⟨H1, H2⟩, (L.rootDefined_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H5)⟩, hp3.1⟩,
      ⟨H4, ⟨⟨H1, H2⟩, (L.rootDefined_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H5)⟩, hp4.1⟩, hp2.1, ?_⟩
  have hq_2 : (4 * e) * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2
      * e * x ^ 4) = 1 * ((2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e
      * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
      * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) := by
    linear_combination (d * x ^ 2) * hq_1
  have hn8 : 4 * e ≠ 0 := by
    rw [show 4 * e = 4 * e by ring]
    exact mul_ne_zero (by norm_num) (H5)
  have hz6 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (4 * e) ^ k1 = ((2 : 𝕜) ^ k1) ^ 2 * e ^ k1 := by
    rw [show 4 * e = (2 : 𝕜) ^ (2 : ℤ) * e by ring, mul_zpow, ← zpow_mul (2 : 𝕜),
        show (2 : ℤ) * k1 = 2 * k1 by ring, hz6]
  have hz5 : (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4) ^ k1 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e
      * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
      * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * 1 * (((2 : 𝕜) ^ k1) ^ 2 * e ^ k1)⁻¹ := by
    rw [zpow_eq_mul_zpow_div_of_factorization hq_2 hn8, hb1, one_zpow]
  rw [hz5]
  have hx1 : (2 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  generalize d ^ k1 = X1 at *
  generalize e ^ k1 = X2 at *
  generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X3 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * X3) ^ k1 = X4 at *
  generalize (2 : 𝕜) ^ k1 = X5 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * X3) ^ k1 = X6 at *
  generalize I.ext.fn "Px" [x] = X7 at *
  field_simp

theorem rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate.heads rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate.heads, rubi01_03_02Rule002PolynomialTimesQuarticPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate.heads rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate.heads, rubi01_03_02Rule002PolynomialTimesQuarticPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_03_02Rule002PolynomialTimesQuarticPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- RUBI 1.3.2 #3, with d^2 + 8 a d e b^(-1) ≥ 0. -/
def rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "e") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "Px" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .root (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))))]
  independent := ["a", "b", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ge (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 0)]
  priority := 203079
  description := "RUBI 1.3.2 #3"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:3" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#3"

/-- The heads `rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate.heads : List HeadSemantics := rubi01_03_02Rule003PolynomialTimesQuarticPowerRewriting.heads

theorem rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate.conditions rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate.body rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate.result rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, Hg1⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = b ^ 2 * e / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H6, H7⟩ := hF
  have hn2 : b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4 ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show b ^ 2 * e / d ^ 2 + b * x + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b * d ^ 2
        * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) * (1 / d ^ 2) by (field_simp), h, zero_mul])
  have hz1 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := b ^ 2 * e / d ^ 2 + b * x + d * x ^ 3 + e
      * x ^ 4) (e := (k1 : 𝕜)) (r := (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4) ^ k1 * ((d ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show b ^ 2 * e / d ^ 2 + b * x + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b * d ^ 2
          * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) * d ^ (-2 : ℤ) by (field_simp), mul_zpow,
          ← zpow_mul d, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H4)
      (by ring) (rfl)
  have hq_1 : d * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 ^ 2 = 8 * b
      * e ^ 2 + d ^ 3 := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)]; field_simp; ring
  have hn3 : 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) ≠ 0 := by
    rw [show 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) = 4 * d
        * e * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (hn2)
  have hn4 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
        * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn5 : b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
      * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
        * x + x ^ 2 = ((2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8
        * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) / (2 * d
        * e) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring)]
    exact div_ne_zero (hn4) (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4))
  have hz2 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e
      * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹ * (e ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
          * e)⁻¹ * x + x ^ 2 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x
          * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 : 𝕜) ^ (-1 : ℤ)
          * d ^ (-1 : ℤ) * e ^ (-1 : ℤ) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  have hn6 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (d ^ 2 + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x
        * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn7 : b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
      * e)⁻¹ * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
        * e)⁻¹ * x + x ^ 2 = ((2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
        * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) / (2 * d
        * e) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring)]
    exact div_ne_zero (hn6) (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4))
  have hp4 := L.pow_eq_of_zpow_eq (v := b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e
      * x ^ 2 - d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹ * (e ^ k1)⁻¹) k1 (hn7)
      (by ring) (by
      rw [show b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
          * e)⁻¹ * x + x ^ 2 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
          * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 : 𝕜) ^ (-1 : ℤ)
          * d ^ (-1 : ℤ) * e ^ (-1 : ℤ) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X4 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H6, ⟨H3, ⟨H2, (L.rootDefined_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H4)⟩, hp3.1⟩, ⟨H3,
      ⟨H2, (L.rootDefined_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H4)⟩, hp4.1⟩, hp2.1, ?_⟩
  have hq_2 : (4 * e) * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) = 1 * ((2
      * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2)
      * d * e * b⁻¹) 2) * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (d ^ 2 + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) := by
    linear_combination (d * x ^ 2) * hq_1
  have hn8 : 4 * e ≠ 0 := by
    rw [show 4 * e = 4 * e by ring]
    exact mul_ne_zero (by norm_num) (H4)
  have hz6 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (4 * e) ^ k1 = ((2 : 𝕜) ^ k1) ^ 2 * e ^ k1 := by
    rw [show 4 * e = (2 : 𝕜) ^ (2 : ℤ) * e by ring, mul_zpow, ← zpow_mul (2 : 𝕜),
        show (2 : ℤ) * k1 = 2 * k1 by ring, hz6]
  have hz5 : (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) ^ k1 = (2 * b
      * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d
      * e * b⁻¹) 2) ^ k1 * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (d ^ 2 + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * 1 * (((2 : 𝕜) ^ k1) ^ 2 * e ^ k1)⁻¹ := by
    rw [zpow_eq_mul_zpow_div_of_factorization hq_2 hn8, hb1, one_zpow]
  rw [hz5]
  have hx1 : (2 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  generalize d ^ k1 = X1 at *
  generalize e ^ k1 = X2 at *
  generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X3 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * X3) ^ k1 = X4 at *
  generalize (2 : 𝕜) ^ k1 = X5 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * X3) ^ k1 = X6 at *
  generalize I.ext.fn "Px" [x] = X7 at *
  field_simp

theorem rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate.heads rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate.heads, rubi01_03_02Rule003PolynomialTimesQuarticPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate.heads rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate.heads, rubi01_03_02Rule003PolynomialTimesQuarticPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_03_02Rule003PolynomialTimesQuarticPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- RUBI 1.3.2 #6, with e (b^2 - 4 a c) a^(-1) + 8 a d e b^(-1) ≥ 0. -/
def rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "e") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))))]
  independent := ["m", "a", "b", "c", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ge (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 0)]
  priority := 203082
  description := "RUBI 1.3.2 #6"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:6" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#6"

/-- The heads `rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.heads : List HeadSemantics := rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewriting.heads

theorem rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.conditions rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.body rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.result rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, H6, ⟨H7, H8⟩, Hg1⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H5
  obtain rfl : a = b ^ 2 * e / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hn2 : b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4 ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by
    rw [show b ^ 2 * e / d ^ 2 + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b
        * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4)
        * (1 / d ^ 2) by (field_simp), h, zero_mul])
  have hz1 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := b ^ 2 * e / d ^ 2 + b * x + c * x ^ 2 + d * x ^ 3 + e
      * x ^ 4) (e := (k1 : 𝕜)) (r := (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3
      * x ^ 3 + d ^ 2 * e * x ^ 4) ^ k1 * ((d ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show b ^ 2 * e / d ^ 2 + b * x + c * x ^ 2 + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b
          * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4)
          * d ^ (-2 : ℤ) by (field_simp), mul_zpow, ← zpow_mul d,
          show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H6)
      (by ring) (rfl)
  have hq_1 : d * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
      * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 ^ 2 = 8 * b * e ^ 2 - 4 * c * d
      * e + d ^ 3 := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)]; field_simp; ring
  have hn3 : 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2
      * e * x ^ 4) ≠ 0 := by
    rw [show 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2
        * e * x ^ 4) = 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3
        * x ^ 3 + d ^ 2 * e * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)) (hn2)
  have hn4 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e * (b ^ 2 + -1 * 4
      * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e
        * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
        * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn5 : b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
      * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
        * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 = ((2
        * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
        * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
        * b⁻¹) 2)) / (2 * d * e) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn4) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6))
  have hz2 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2)
      * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
      * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x
      * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹
      * (e ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * d⁻¹ + (d + I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
          * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 = (2
          * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
          * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)
          * (2 : 𝕜) ^ (-1 : ℤ) * d ^ (-1 : ℤ)
          * e ^ (-1 : ℤ) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  have hn6 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e * (b ^ 2 + -1 * 4
      * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e
        * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
        * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn7 : b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
      * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2
        * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2 = ((2
        * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
        * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e
        * b⁻¹) 2)) / (2 * d * e) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn6) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6))
  have hp4 := L.pow_eq_of_zpow_eq (v := b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2
      * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
      * e)⁻¹ * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d
      * x * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹
      * (e ^ k1)⁻¹) k1 (hn7)
      (by ring) (by
      rw [show b * d⁻¹ + (d + -1 * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c)
          * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
          * x + x ^ 2 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (e
          * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
          * e / d ^ 2) * d * e * b⁻¹) 2) * (2 : 𝕜) ^ (-1 : ℤ) * d ^ (-1 : ℤ)
          * e ^ (-1 : ℤ) by (generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨H9, H10⟩, ⟨H5, ⟨⟨H2, H3⟩, (L.rootDefined_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H6)⟩,
      hp3.1⟩, ⟨H5, ⟨⟨H2, H3⟩, (L.rootDefined_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H6)⟩, hp4.1⟩,
      hp2.1, ?_⟩
  have hq_2 : (4 * e) * (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2
      * e * x ^ 4) = 1 * ((2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e
      * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
      * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) := by
    linear_combination (d * x ^ 2) * hq_1
  have hn8 : 4 * e ≠ 0 := by
    rw [show 4 * e = 4 * e by ring]
    exact mul_ne_zero (by norm_num) (H6)
  have hz6 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (4 * e) ^ k1 = ((2 : 𝕜) ^ k1) ^ 2 * e ^ k1 := by
    rw [show 4 * e = (2 : 𝕜) ^ (2 : ℤ) * e by ring, mul_zpow, ← zpow_mul (2 : 𝕜),
        show (2 : ℤ) * k1 = 2 * k1 by ring, hz6]
  have hz5 : (b ^ 2 * e + b * d ^ 2 * x + c * d ^ 2 * x ^ 2 + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4) ^ k1 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (e
      * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
      * I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * 1 * (((2 : 𝕜) ^ k1) ^ 2 * e ^ k1)⁻¹ := by
    rw [zpow_eq_mul_zpow_div_of_factorization hq_2 hn8, hb1, one_zpow]
  rw [hz5]
  have hx1 : (2 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  generalize I.root (e * (b ^ 2 + -1 * 4 * (b ^ 2 * e / d ^ 2) * c) * (b ^ 2 * e / d ^ 2)⁻¹ + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *
  generalize P.pow x m = X2 at *
  generalize d ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * X1) ^ k1 = X5 at *
  generalize (2 : 𝕜) ^ k1 = X6 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * X1) ^ k1 = X7 at *
  generalize I.ext.fn "Px" [x] = X8 at *
  field_simp

theorem rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.heads rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.heads, rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.heads rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.heads, rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_03_02Rule006XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- RUBI 1.3.2 #7, with d^2 + 8 a d e b^(-1) ≥ 0. -/
def rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .mul (.pow (.var "e") (.var "p")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.fn "Px" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .root (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 2)))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))) (.var "x"))) (.pow (.var "x") (.int 2))) (.var "p"))))]
  independent := ["m", "a", "b", "d", "e", "p"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .int (.var "p"),
    .gt (.int 0) (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "e"))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ge (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "d")) (.var "e")) (.pow (.var "b") (.int (-1))))) (.int 0)]
  priority := 203083
  description := "RUBI 1.3.2 #7"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p:7" "1 Algebraic functions/1.3 Polynomial products/1.3.2 u (a+b x+c x^2+d x^3+e x^4)^p.m#7"

/-- The heads `rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.heads : List HeadSemantics := rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewriting.heads

theorem rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.conditions rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.body rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.result rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = b ^ 2 * e / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn2 : b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4 ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show b ^ 2 * e / d ^ 2 + b * x + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b * d ^ 2
        * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) * (1 / d ^ 2) by (field_simp), h, zero_mul])
  have hz1 : d ^ (-(2 * k1)) = ((d ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := b ^ 2 * e / d ^ 2 + b * x + d * x ^ 3 + e
      * x ^ 4) (e := (k1 : 𝕜)) (r := (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e
      * x ^ 4) ^ k1 * ((d ^ k1) ^ 2)⁻¹) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show b ^ 2 * e / d ^ 2 + b * x + d * x ^ 3 + e * x ^ 4 = (b ^ 2 * e + b * d ^ 2
          * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) * d ^ (-2 : ℤ) by (field_simp), mul_zpow,
          ← zpow_mul d, show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1])
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H5)
      (by ring) (rfl)
  have hq_1 : d * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 ^ 2 = 8 * b
      * e ^ 2 + d ^ 3 := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)]; field_simp; ring
  have hn3 : 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) ≠ 0 := by
    rw [show 4 * d * e * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) = 4 * d
        * e * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (hn2)
  have hn4 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
        * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn5 : b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
      * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 * e)⁻¹
        * x + x ^ 2 = ((2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8
        * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) / (2 * d
        * e) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn4) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5))
  have hz2 : (2 : 𝕜) ^ (-k1) = ((2 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e
      * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹ * (e ^ k1)⁻¹) k1 (hn5)
      (by ring) (by
      rw [show b * d⁻¹ + (d + I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
          * e)⁻¹ * x + x ^ 2 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x
          * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 : 𝕜) ^ (-1 : ℤ)
          * d ^ (-1 : ℤ) * e ^ (-1 : ℤ) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  have hn6 : 2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (d ^ 2 + 8 * (b ^ 2
      * e / d ^ 2) * d * e * b⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (d * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x
        * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) * h + (d ^ 2 * x ^ 2) * hq_1)
  have hn7 : b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
      * e)⁻¹ * x + x ^ 2 ≠ 0 := by
    rw [show b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
        * e)⁻¹ * x + x ^ 2 = ((2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
        * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) / (2 * d
        * e) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn6) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5))
  have hp4 := L.pow_eq_of_zpow_eq (v := b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e
      * b⁻¹) 2) * (2 * e)⁻¹ * x + x ^ 2) (e := (k1 : 𝕜)) (r := (2 * b * e + d ^ 2 * x + 2 * d * e
      * x ^ 2 - d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1
      * ((2 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹ * (e ^ k1)⁻¹) k1 (hn7)
      (by ring) (by
      rw [show b * d⁻¹ + (d + -1 * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2
          * e)⁻¹ * x + x ^ 2 = (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x
          * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) * (2 : 𝕜) ^ (-1 : ℤ)
          * d ^ (-1 : ℤ) * e ^ (-1 : ℤ) by (generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *; field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul (2 : 𝕜), ← zpow_mul d, ← zpow_mul e, show (-1 : ℤ) * k1 = -k1 by ring, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨H7, H8⟩, ⟨H4, ⟨H3, (L.rootDefined_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H5)⟩, hp3.1⟩,
      ⟨H4, ⟨H3, (L.rootDefined_of_nonneg _ Hg1)⟩, mul_ne_zero (by norm_num) (H5)⟩, hp4.1⟩, hp2.1, ?_⟩
  have hq_2 : (4 * e) * (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) = 1 * ((2
      * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2)
      * d * e * b⁻¹) 2) * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (d ^ 2 + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2)) := by
    linear_combination (d * x ^ 2) * hq_1
  have hn8 : 4 * e ≠ 0 := by
    rw [show 4 * e = 4 * e by ring]
    exact mul_ne_zero (by norm_num) (H5)
  have hz6 : (2 : 𝕜) ^ (2
      * k1) = ((2 : 𝕜) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hb1 : (4 * e) ^ k1 = ((2 : 𝕜) ^ k1) ^ 2 * e ^ k1 := by
    rw [show 4 * e = (2 : 𝕜) ^ (2 : ℤ) * e by ring, mul_zpow, ← zpow_mul (2 : 𝕜),
        show (2 : ℤ) * k1 = 2 * k1 by ring, hz6]
  have hz5 : (b ^ 2 * e + b * d ^ 2 * x + d ^ 3 * x ^ 3 + d ^ 2 * e * x ^ 4) ^ k1 = (2 * b
      * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d
      * e * b⁻¹) 2) ^ k1 * (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * I.root (d ^ 2 + 8
      * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2) ^ k1 * 1 * (((2 : 𝕜) ^ k1) ^ 2 * e ^ k1)⁻¹ := by
    rw [zpow_eq_mul_zpow_div_of_factorization hq_2 hn8, hb1, one_zpow]
  rw [hz5]
  have hx1 : (2 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  generalize I.root (d ^ 2 + 8 * (b ^ 2 * e / d ^ 2) * d * e * b⁻¹) 2 = X1 at *
  generalize P.pow x m = X2 at *
  generalize d ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 + d * x * X1) ^ k1 = X5 at *
  generalize (2 : 𝕜) ^ k1 = X6 at *
  generalize (2 * b * e + d ^ 2 * x + 2 * d * e * x ^ 2 - d * x * X1) ^ k1 = X7 at *
  generalize I.ext.fn "Px" [x] = X8 at *
  field_simp

theorem rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.heads rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.heads, rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.heads rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate.heads, rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => rubi01_03_02Rule007XPowerTimesPolynomialTimesQuarticPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting.conditions rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting.body rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, H1, ⟨H2, rfl⟩, ⟨H3, rfl⟩, ⟨H4, rfl⟩, H5, H6, H7, H8⟩ := hc
  have hn1 : -b ≠ 0 := fun h => H5 (by linear_combination -h)
  refine (eventually_ne_zero_linear (a) (b := -b) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting.conditions (undefinedAtZerosOf rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting.body rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting.excluded) rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting.result rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, H1, ⟨H2, rfl⟩, ⟨H3, rfl⟩, ⟨H4, rfl⟩, H5, H6, H7, H8⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨H9, H13⟩, Hx⟩ := hF
  have hn1 : a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
      * x ^ 4 ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show a + b * x + b ^ 2 * a⁻¹ * x ^ 2 + b ^ 3 * (a ^ 2)⁻¹ * x ^ 3 + b ^ 4 * (a ^ 3)⁻¹
        * x ^ 4 = (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
        * x ^ 4) * (1 / a ^ 3) by (field_simp), h, zero_mul])
  have hz1 : a ^ (-(3 * k1)) = ((a ^ k1) ^ 3)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-3) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x + b ^ 2 * a⁻¹ * x ^ 2 + b ^ 3 * (a ^ 2)⁻¹ * x ^ 3 + b ^ 4
      * (a ^ 3)⁻¹ * x ^ 4) (e := (k1 : 𝕜)) (r := (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2
      * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4 * x ^ 4) ^ k1
      * ((a ^ k1) ^ 3)⁻¹) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show a + b * x + b ^ 2 * a⁻¹ * x ^ 2 + b ^ 3 * (a ^ 2)⁻¹ * x ^ 3 + b ^ 4 * (a ^ 3)⁻¹
          * x ^ 4 = (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
          * x ^ 4) * a ^ (-3 : ℤ) by (field_simp), mul_zpow, ← zpow_mul a,
          show (-3 : ℤ) * k1 = -(3 * k1) by ring, hz1])
  have hz2 : a ^ (3 * k1) = (a ^ k1) ^ 3 := zpow_eq_of_exponent_shift (n := k1) H1 3 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a) (e := 3 * (k1 : 𝕜)) (r := (a ^ k1) ^ 3) (3 * k1) (H1)
      (by push_cast; ring) (hz2)
  have hn2 : -a + b * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn3 : a ^ 5 + -1 * b ^ 5 * x ^ 5 ≠ 0 := by
    rw [show a ^ 5 + -1 * b ^ 5 * x ^ 5 = (-1) * (-a + b * x) * (a ^ 4 + a ^ 3 * b * x + a ^ 2
        * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4 * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn1)
  have hp3 := L.pow_eq_of_zpow_eq (v := a ^ 5 + -1 * b ^ 5 * x ^ 5) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1
      * (-a + b * x) ^ k1 * (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3
      * x ^ 3 + b ^ 4 * x ^ 4) ^ k1) k1 (hn3)
      (by ring) (by
      rw [show a ^ 5 + -1 * b ^ 5 * x ^ 5 = (-1 : 𝕜) * (-a + b * x) * (a ^ 4 + a ^ 3 * b
          * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4 * x ^ 4) by ring, mul_zpow,
          mul_zpow])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + -1 * b * x) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * (-a + b
      * x) ^ k1) k1 (Hx)
      (by ring) (by
      rw [show a + -1 * b * x = (-1 : 𝕜) * (-a + b * x) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H9, hp3.1⟩, hp4.1,
      mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 hn2))⟩, ⟨hp2.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H1))⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : (-a + b * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  generalize (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
      * x ^ 4) ^ k1 = X1 at *
  generalize a ^ k1 = X2 at *
  generalize (-1 : 𝕜) ^ k1 = X3 at *
  generalize (-a + b * x) ^ k1 = X4 at *
  generalize I.ext.fn "Px" [x] = X5 at *
  field_simp

theorem rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting.heads rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting.heads, Heads.isPolynomial], fun E _ => ⟨rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting.heads rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => ⟨rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E), rubi01_03_02Rule008PolynomialTimesQuarticPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

theorem rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting.conditions rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting.body rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, H1, ⟨H2, rfl⟩, ⟨H3, rfl⟩, ⟨H4, rfl⟩, H5, H6, H7, H8, H9⟩ := hc
  have hn1 : -b ≠ 0 := fun h => H6 (by linear_combination -h)
  refine (eventually_ne_zero_linear (a) (b := -b) hn1 x).mono fun y h => ?_
  exact fun h0 => h (by linear_combination h0)

theorem rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting.conditions (undefinedAtZerosOf rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting.body rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting.excluded) rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting.result rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, -, H1, ⟨H2, rfl⟩, ⟨H3, rfl⟩, ⟨H4, rfl⟩, H5, H6, H7, H8, H9⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H10, H11⟩, H15⟩, Hx⟩ := hF
  have hn1 : a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
      * x ^ 4 ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by
    rw [show a + b * x + b ^ 2 * a⁻¹ * x ^ 2 + b ^ 3 * (a ^ 2)⁻¹ * x ^ 3 + b ^ 4 * (a ^ 3)⁻¹
        * x ^ 4 = (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
        * x ^ 4) * (1 / a ^ 3) by (field_simp), h, zero_mul])
  have hz1 : a ^ (-(3 * k1)) = ((a ^ k1) ^ 3)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-3) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x + b ^ 2 * a⁻¹ * x ^ 2 + b ^ 3 * (a ^ 2)⁻¹ * x ^ 3 + b ^ 4
      * (a ^ 3)⁻¹ * x ^ 4) (e := (k1 : 𝕜)) (r := (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2
      * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4 * x ^ 4) ^ k1
      * ((a ^ k1) ^ 3)⁻¹) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (by
      rw [show a + b * x + b ^ 2 * a⁻¹ * x ^ 2 + b ^ 3 * (a ^ 2)⁻¹ * x ^ 3 + b ^ 4 * (a ^ 3)⁻¹
          * x ^ 4 = (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
          * x ^ 4) * a ^ (-3 : ℤ) by (field_simp), mul_zpow, ← zpow_mul a,
          show (-3 : ℤ) * k1 = -(3 * k1) by ring, hz1])
  have hz2 : a ^ (3 * k1) = (a ^ k1) ^ 3 := zpow_eq_of_exponent_shift (n := k1) H1 3 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a) (e := 3 * (k1 : 𝕜)) (r := (a ^ k1) ^ 3) (3 * k1) (H1)
      (by push_cast; ring) (hz2)
  have hn2 : -a + b * x ≠ 0 := fun h => Hx (by linear_combination -1 * h)
  have hn3 : a ^ 5 + -1 * b ^ 5 * x ^ 5 ≠ 0 := by
    rw [show a ^ 5 + -1 * b ^ 5 * x ^ 5 = (-1) * (-a + b * x) * (a ^ 4 + a ^ 3 * b * x + a ^ 2
        * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4 * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn1)
  have hp3 := L.pow_eq_of_zpow_eq (v := a ^ 5 + -1 * b ^ 5 * x ^ 5) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1
      * (-a + b * x) ^ k1 * (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3
      * x ^ 3 + b ^ 4 * x ^ 4) ^ k1) k1 (hn3)
      (by ring) (by
      rw [show a ^ 5 + -1 * b ^ 5 * x ^ 5 = (-1 : 𝕜) * (-a + b * x) * (a ^ 4 + a ^ 3 * b
          * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4 * x ^ 4) by ring, mul_zpow,
          mul_zpow])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + -1 * b * x) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * (-a + b
      * x) ^ k1) k1 (Hx)
      (by ring) (by
      rw [show a + -1 * b * x = (-1 : 𝕜) * (-a + b * x) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨H10, H11⟩, hp3.1⟩, hp4.1,
      mul_ne_zero ((zpow_ne_zero k1 (by norm_num))) ((zpow_ne_zero k1 hn2))⟩, ⟨hp2.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H1))⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : (-a + b * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  generalize P.pow x m = X1 at *
  generalize (a ^ 4 + a ^ 3 * b * x + a ^ 2 * b ^ 2 * x ^ 2 + a * b ^ 3 * x ^ 3 + b ^ 4
      * x ^ 4) ^ k1 = X2 at *
  generalize a ^ k1 = X3 at *
  generalize (-1 : 𝕜) ^ k1 = X4 at *
  generalize (-a + b * x) ^ k1 = X5 at *
  generalize I.ext.fn "Px" [x] = X6 at *
  field_simp

theorem rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting.heads rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting.heads, Heads.isPolynomial], fun E _ => ⟨rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting.heads rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting.heads, Heads.isPolynomial],
      fun E _ => ⟨rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E), rubi01_03_02Rule009XPowerTimesPolynomialTimesQuarticPowerRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

attribute [local simp] intValue_neg_one intValue_two intValue_four

private def negativeQuarticLeadingSample {𝕜 : Type*} [Ring 𝕜] (s : String) : 𝕜 :=
  if s = "a" then 71 else if s = "b" then 96 else if s = "c" then -10 else -1

/-- At `a=71`, `b=96`, `c=-10`, `e=-1`, `x=1` the quartic equals 156, but
its printed result requires `√e`. The parameter equations hold exactly. -/
theorem rubi01_03_02Rule015XOverSqrtQuarticClosedForm_not_holds_real :
    ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule015XOverSqrtQuarticClosedForm.heads rubi01_03_02Rule015XOverSqrtQuarticClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : ∀ c ∈ rubi01_03_02Rule015XOverSqrtQuarticClosedForm.conditions,
      ConditionHoldsWithPowers I P negativeQuarticLeadingSample c := by
    norm_num [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, negativeQuarticLeadingSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, I, P, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]
    have e2 : P.pow (-10 : ℝ) 2 = (-10 : ℝ) ^ (2 : ℕ) := by
      convert K.pow_int (-10) 2 using 1; norm_num
    have e3 : P.pow (-10 : ℝ) 3 = (-10 : ℝ) ^ (3 : ℕ) := by
      convert K.pow_int (-10) 3 using 1; norm_num
    have e96 : P.pow (96 : ℝ) 2 = (96 : ℝ) ^ (2 : ℕ) := by
      convert K.pow_int 96 2 using 1; norm_num
    norm_num [show (PowerExtension.realWithHeads E) = P from rfl, e2, e3, e96]
  have hF : ∀ᶠ x in 𝓝 (1 : ℝ), DefinedWithPowers I P (Function.update negativeQuarticLeadingSample "x" x)
      rubi01_03_02Rule015XOverSqrtQuarticClosedForm.body := by
    have dq : ContinuousAt (fun x : ℝ => 71 + 96 * x - 10 * x ^ 2 - x ^ 4) 1 := by fun_prop
    have near := dq (isOpen_Ioi.mem_nhds (show ((fun x : ℝ => 71 + 96 * x - 10 * x ^ 2 - x ^ 4) 1) > 0 from by norm_num))
    filter_upwards [near] with x hx
    change (71 + 96 * x - 10 * x ^ 2 - x ^ 4) > 0 at hx
    have hsqrt : Real.sqrt (71 + 96 * x - 10 * x ^ 2 - x ^ 4) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hx)
    have e : (71 : ℝ) + 96 * x + -10 * x ^ 2 - x ^ 4 = 71 + 96 * x - 10 * x ^ 2 - x ^ 4 := by ring
    simp [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, negativeQuarticLeadingSample, DefinedWithPowers, evalWithPowers,
      I, P, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, K.pow_int _ 2, K.pow_int _ 4, zpow_natCast,
      neg_mul, ← sub_eq_add_neg, e, hx, hsqrt, PowerExtension.realWithHeads]
    linarith only [hx]
  have bad := (h.2 E hE negativeQuarticLeadingSample hc 1 hF).1.self_of_nhds
  norm_num [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, negativeQuarticLeadingSample, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] at bad

/-- At `a=71`, `b=96`, `c=-10`, `e=-1`, `x=1` the quartic equals 156, but
its printed result requires `√e`. The parameter equations hold exactly. -/
theorem rubi01_03_02Rule015XOverSqrtQuarticClosedForm_not_holds_off_all_cuts :
    ¬CalculusRule.HoldsOffAllCutsWithHeads rubi01_03_02Rule015XOverSqrtQuarticClosedForm.heads rubi01_03_02Rule015XOverSqrtQuarticClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_03_02Rule015XOverSqrtQuarticClosedForm.conditions,
      ConditionHoldsWithPowers I P negativeQuarticLeadingSample c := by
    norm_num [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, negativeQuarticLeadingSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, I, P, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
    have e2 : P.pow (-10 : ℂ) 2 = (-10 : ℂ) ^ (2 : ℕ) := by
      convert K.pow_int (-10) 2 using 1; norm_num
    have e3 : P.pow (-10 : ℂ) 3 = (-10 : ℂ) ^ (3 : ℕ) := by
      convert K.pow_int (-10) 3 using 1; norm_num
    have e96 : P.pow (96 : ℂ) 2 = (96 : ℂ) ^ (2 : ℕ) := by
      convert K.pow_int 96 2 using 1; norm_num
    norm_num [show (PowerExtension.complexWithHeads E) = P from rfl, e2, e3, e96]
  have hF : ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers I P (Function.update negativeQuarticLeadingSample "x" x)
      rubi01_03_02Rule015XOverSqrtQuarticClosedForm.body := by
    have dq : ContinuousAt (fun x : ℂ => 71 + 96 * x - 10 * x ^ 2 - x ^ 4) 1 := by fun_prop
    have near := dq (Complex.isOpen_slitPlane.mem_nhds (show ((fun x : ℂ => 71 + 96 * x - 10 * x ^ 2 - x ^ 4) 1) ∈ Complex.slitPlane from Or.inl (by norm_num)))
    filter_upwards [near] with x hx
    change (71 + 96 * x - 10 * x ^ 2 - x ^ 4) ∈ Complex.slitPlane at hx
    have hsqrt : ComplexFunctions.sqrt (71 + 96 * x - 10 * x ^ 2 - x ^ 4) ≠ 0 := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hx)
    have e : (71 : ℂ) + 96 * x + -10 * x ^ 2 - x ^ 4 = 71 + 96 * x - 10 * x ^ 2 - x ^ 4 := by ring
    simp [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, negativeQuarticLeadingSample, DefinedWithPowers, evalWithPowers,
      I, P, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, K.pow_int _ 2, K.pow_int _ 4, zpow_natCast,
      neg_mul, ← sub_eq_add_neg, e, hx, hsqrt, PowerExtension.complexWithHeads]
  have bad := (h.2 E hE negativeQuarticLeadingSample hc 1 hF).1.self_of_nhds
  norm_num [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, negativeQuarticLeadingSample, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_ofNat] at bad

private def quarticPoleSample (s : String) : ℂ :=
  if s = "a" then (71 / 2) * Complex.I else if s = "b" then 48 * (1 + Complex.I)
  else if s = "c" then -10 else 2 * Complex.I

/-- At `x = 0`, the source quartic has value `71i/2` but the result divides by `x`. -/
theorem rubi01_03_02Rule015XOverSqrtQuarticClosedForm_not_holds_complex :
    ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_02Rule015XOverSqrtQuarticClosedForm.heads rubi01_03_02Rule015XOverSqrtQuarticClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_03_02Rule015XOverSqrtQuarticClosedForm.conditions,
      ConditionHoldsWithPowers I P quarticPoleSample c := by
    norm_num [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, quarticPoleSample, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, I, P, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
    have e2 : P.pow (-10 : ℂ) 2 = (-10 : ℂ) ^ (2 : ℕ) := by
      convert K.pow_int (-10) 2 using 1; norm_num
    have e3 : P.pow (-10 : ℂ) 3 = (-10 : ℂ) ^ (3 : ℕ) := by
      convert K.pow_int (-10) 3 using 1; norm_num
    have eb : P.pow (48 * (1 + Complex.I)) 2 = (48 * (1 + Complex.I)) ^ (2 : ℕ) := by
      convert K.pow_int (48 * (1 + Complex.I)) 2 using 1; norm_num
    norm_num [show (PowerExtension.complexWithHeads E) = P from rfl, e2, e3, eb, Complex.ext_iff, Complex.mul_re, Complex.mul_im, pow_two]
  have hK : rubi01_03_02Rule015XOverSqrtQuarticClosedForm.ConstantsAreOffCuts E quarticPoleSample := by
    constants_off_cuts [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, quarticPoleSample,
      Complex.cpow_ofNat, Complex.cpow_neg_one, Complex.mem_slitPlane_iff, Complex.mul_im]
  have hF : ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers I P (Function.update quarticPoleSample "x" x)
      rubi01_03_02Rule015XOverSqrtQuarticClosedForm.body := by
    have dq : ContinuousAt (fun x : ℂ => (71 / 2) * Complex.I + 48 * (1 + Complex.I) * x + -(10 * x ^ 2) + 2 * Complex.I * x ^ 4) 0 := by fun_prop
    have near := dq (Complex.isOpen_slitPlane.mem_nhds (show ((fun x : ℂ => (71 / 2) * Complex.I + 48 * (1 + Complex.I) * x + -(10 * x ^ 2) + 2 * Complex.I * x ^ 4) 0) ∈ Complex.slitPlane from by norm_num [Complex.mem_slitPlane_iff, Complex.mul_im]))
    filter_upwards [near] with x hx
    change ((71 / 2) * Complex.I + 48 * (1 + Complex.I) * x + -(10 * x ^ 2) + 2 * Complex.I * x ^ 4) ∈ Complex.slitPlane at hx
    have hsqrt : ComplexFunctions.sqrt ((71 / 2) * Complex.I + 48 * (1 + Complex.I) * x + -(10 * x ^ 2) + 2 * Complex.I * x ^ 4) ≠ 0 := (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hx)
    simp [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, quarticPoleSample, DefinedWithPowers, evalWithPowers,
      I, P, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, K.pow_int _ 2, K.pow_int _ 4, zpow_natCast, neg_mul,
      hx, hsqrt, PowerExtension.complexWithHeads]
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE quarticPoleSample hK hc 0 hF).1.self_of_nhds
  norm_num [rubi01_03_02Rule015XOverSqrtQuarticClosedForm, quarticPoleSample, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_ofNat, Complex.cpow_neg_one, Function.update] at bad

end

end OSR.Rubi
