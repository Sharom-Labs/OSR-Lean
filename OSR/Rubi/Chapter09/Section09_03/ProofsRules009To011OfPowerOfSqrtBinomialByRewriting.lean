module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules009To068
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi09_03Rule009FunctionUnevaluated_holds_real : rubi09_03Rule009FunctionUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi09_03Rule009FunctionUnevaluated_holds_complex : rubi09_03Rule009FunctionUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 9.4 #5, with a e^2 - c f^2 ≠ 0. -/
def rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate : CalculusRule where
  id := "integration.rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.var "m")))
  result := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.app2 .mul (.int (-1)) (.var "m")))))]
  independent := ["u", "e", "a", "b", "n", "f", "c", "d", "m"]
  conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0)]
  priority := 208148
  description := "RUBI 9.4 #5"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:5" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#5"

theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate.conditions rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate.body rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate.result rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "n" = n, env "f" = f,
      env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : b = d * f ^ 2 / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hn2 : a * e ^ 2 - c * f ^ 2 ≠ 0 := fun h => H7 (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a * e ^ 2 + -1 * c * f ^ 2) (e := (k1 : 𝕜)) (r := (a * e ^ 2 - c
      * f ^ 2) ^ k1) k1 (H7)
      (by ring) (by
      rw [show a * e ^ 2 + -1 * c * f ^ 2 = (a * e ^ 2 - c * f ^ 2) by ring, ])
  simp only [hp1.2]
  have hp2 := L.pow_eq_of_zpow_eq (v := e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 + f
      * I.root (c + d * P.pow x n) 2) (e := (k1 : 𝕜)) (r := (e * I.root (a + d * f ^ 2 / e ^ 2
      * P.pow x n) 2 + f * I.root (c + d * P.pow x n) 2) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hq_1 : e ^ 2 * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 ^ 2 = P.pow x n * d
      * f ^ 2 + a * e ^ 2 := by
    rw [L.root_sq _ H9]; field_simp; ring
  have hq_2 : I.root (c + d * P.pow x n) 2 ^ 2 = P.pow x n * d + c := by
    rw [L.root_sq _ H11]; ring
  have hn3 : -(e ^ 2 * (a * e ^ 2 - c * f ^ 2)) ≠ 0 := by
    rw [show -(e ^ 2 * (a * e ^ 2 - c * f ^ 2)) = (-1) * e ^ 2 * (a * e ^ 2 - c * f ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H2)) (hn2)
  have hn4 : e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 - f * I.root (c + d
      * P.pow x n) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -(e ^ 2 * (e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 + f
        * I.root (c + d * P.pow x n) 2)) * h + e ^ 2 * hq_1 + -(e ^ 2 * f ^ 2) * hq_2)
  have hn5 : e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 + -1 * f * I.root (c + d
      * P.pow x n) 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hz1 : (e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 - f * I.root (c + d
      * P.pow x n) 2) ^ (-k1) = ((e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 - f
      * I.root (c + d * P.pow x n) 2) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn4 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 + -1 * f
      * I.root (c + d * P.pow x n) 2) (e := -1 * (k1 : 𝕜)) (r := ((e * I.root (a + d
      * f ^ 2 / e ^ 2 * P.pow x n) 2 - f * I.root (c + d * P.pow x n) 2) ^ k1)⁻¹) (-k1) (hn5)
      (by push_cast; ring) (by
      rw [show e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 + -1 * f * I.root (c + d
          * P.pow x n) 2 = (e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 - f * I.root (c + d
          * P.pow x n) 2) by ring, hz1])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨⟨⟨H8, H9⟩, H8, H11⟩, hp3.1⟩, hp1.1, ?_⟩
  have hq_3 : 1 * (a * e ^ 2 - c * f ^ 2) = 1 * ((e * I.root (a + d * f ^ 2 / e ^ 2
      * P.pow x n) 2 + f * I.root (c + d * P.pow x n) 2) * (e * I.root (a + d * f ^ 2 / e ^ 2
      * P.pow x n) 2 - f * I.root (c + d * P.pow x n) 2)) := by
    linear_combination f ^ 2 * hq_2 + -1 * hq_1
  have hz2 : (a * e ^ 2 - c * f ^ 2) ^ k1 = (e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 + f
      * I.root (c + d * P.pow x n) 2) ^ k1 * (e * I.root (a + d * f ^ 2 / e ^ 2
      * P.pow x n) 2 - f * I.root (c + d * P.pow x n) 2) ^ k1 * 1 * 1⁻¹ := by
    rw [zpow_eq_mul_zpow_div_of_factorization hq_3 (by norm_num), one_zpow]
  rw [hz2]
  have hx1 : (e * I.root (a + d * f ^ 2 / e ^ 2 * P.pow x n) 2 - f * I.root (c + d
      * P.pow x n) 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn4)
  generalize P.pow x n = X1 at *
  generalize I.root (a + d * f ^ 2 / e ^ 2 * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  generalize (e * I.root (a + d * f ^ 2 / e ^ 2 * X1) 2 + f * I.root (c + d * X1) 2) ^ k1 = X4 at *
  generalize (e * I.root (a + d * f ^ 2 / e ^ 2 * X1) 2 - f * I.root (c + d * X1) 2) ^ k1 = X5 at *
  field_simp

theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_real : rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate.HoldsForAllExponents .real := rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_off_all_cuts : rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate.HoldsOffAllCuts .complex := rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_complex : rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_off_all_cuts

/-- RUBI 9.4 #6, with b e^2 - d f^2 ≠ 0. -/
def rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate : CalculusRule where
  id := "integration.rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate"; legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.var "m")))
  result := (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.var "m")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .mul (.var "m") (.var "n")))) (.pow (.app2 .add (.app2 .mul (.var "e") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)))) (.app2 .mul (.int (-1)) (.var "m")))))]
  independent := ["u", "e", "a", "b", "n", "f", "c", "d", "m"]
  conditions := [.int (.var "m"),
    .gt (.int 0) (.var "m"),
    .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
    .ne (.var "u") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.int 0)]
  priority := 208149
  description := "RUBI 9.4 #6"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:6" "9 Miscellaneous/9.4 Miscellaneous integration rules.m#6"

theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate.conditions rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate.body rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate.result rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "n" = n, env "f" = f,
      env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨⟨k1, rfl⟩, -, hq1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = c * f ^ 2 / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hn2 : b * e ^ 2 - d * f ^ 2 ≠ 0 := fun h => H7 (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := b * e ^ 2 + -1 * d * f ^ 2) (e := (k1 : 𝕜)) (r := (b * e ^ 2 - d
      * f ^ 2) ^ k1) k1 (H7)
      (by ring) (by
      rw [show b * e ^ 2 + -1 * d * f ^ 2 = (b * e ^ 2 - d * f ^ 2) by ring, ])
  have hp2 := L.shift (v := x) (e := (k1 : 𝕜) * n) (r := P.pow x n ^ k1) k1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.pow_eq_of_zpow_eq (v := e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 + f
      * I.root (c + d * P.pow x n) 2) (e := (k1 : 𝕜)) (r := (e * I.root (c * f ^ 2 / e ^ 2 + b
      * P.pow x n) 2 + f * I.root (c + d * P.pow x n) 2) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hq_1 : e ^ 2 * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 ^ 2 = P.pow x n * b
      * e ^ 2 + c * f ^ 2 := by
    rw [L.root_sq _ H9]; field_simp; ring
  have hq_2 : I.root (c + d * P.pow x n) 2 ^ 2 = P.pow x n * d + c := by
    rw [L.root_sq _ H11]; ring
  have hn3 : -(P.pow x n * e ^ 2 * (b * e ^ 2 - d * f ^ 2)) ≠ 0 := by
    rw [show -(P.pow x n * e ^ 2 * (b * e ^ 2 - d * f ^ 2)) = (-1) * P.pow x n * e ^ 2 * (b
        * e ^ 2 - d * f ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.pow_ne H8))) (pow_ne_zero _ H2)) (hn2)
  have hn4 : e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 - f * I.root (c + d
      * P.pow x n) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -(e ^ 2 * (e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 + f
        * I.root (c + d * P.pow x n) 2)) * h + e ^ 2 * hq_1 + -(e ^ 2 * f ^ 2) * hq_2)
  have hn5 : e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 + -1 * f * I.root (c + d
      * P.pow x n) 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hz1 : (e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 - f * I.root (c + d
      * P.pow x n) 2) ^ (-k1) = ((e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 - f
      * I.root (c + d * P.pow x n) 2) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn4 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 + -1 * f
      * I.root (c + d * P.pow x n) 2) (e := -1 * (k1 : 𝕜)) (r := ((e * I.root (c
      * f ^ 2 / e ^ 2 + b * P.pow x n) 2 - f * I.root (c + d * P.pow x n) 2) ^ k1)⁻¹) (-k1) (hn5)
      (by push_cast; ring) (by
      rw [show e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 + -1 * f * I.root (c + d
          * P.pow x n) 2 = (e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 - f * I.root (c + d
          * P.pow x n) 2) by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp2.1, ⟨⟨H8, H9⟩, H8, H11⟩, hp4.1⟩, hp1.1, ?_⟩
  have hq_3 : P.pow x n * (b * e ^ 2 - d * f ^ 2) = 1 * ((e * I.root (c * f ^ 2 / e ^ 2 + b
      * P.pow x n) 2 + f * I.root (c + d * P.pow x n) 2) * (e * I.root (c * f ^ 2 / e ^ 2 + b
      * P.pow x n) 2 - f * I.root (c + d * P.pow x n) 2)) := by
    linear_combination f ^ 2 * hq_2 + -1 * hq_1
  have hb1 : (P.pow x n) ^ k1 = P.pow x n ^ k1 := by
    rw [show P.pow x n = P.pow x n by ring, ]
  have hz2 : (b * e ^ 2 - d * f ^ 2) ^ k1 = (e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 + f
      * I.root (c + d * P.pow x n) 2) ^ k1 * (e * I.root (c * f ^ 2 / e ^ 2 + b
      * P.pow x n) 2 - f * I.root (c + d * P.pow x n) 2) ^ k1 * 1 * (P.pow x n ^ k1)⁻¹ := by
    rw [zpow_eq_mul_zpow_div_of_factorization hq_3 (L.pow_ne H8), hb1, one_zpow]
  rw [hz2]
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H8))
  have hx3 : (e * I.root (c * f ^ 2 / e ^ 2 + b * P.pow x n) 2 - f * I.root (c + d
      * P.pow x n) 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn4)
  generalize P.pow x n = X1 at *
  generalize I.root (c * f ^ 2 / e ^ 2 + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  generalize X1 ^ k1 = X4 at *
  generalize (e * I.root (c * f ^ 2 / e ^ 2 + b * X1) 2 + f * I.root (c + d * X1) 2) ^ k1 = X5 at *
  generalize (e * I.root (c * f ^ 2 / e ^ 2 + b * X1) 2 - f * I.root (c + d * X1) 2) ^ k1 = X6 at *
  field_simp

theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_real : rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate.HoldsForAllExponents .real := rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_off_all_cuts : rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate.HoldsOffAllCuts .complex := rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_complex : rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate_holds_off_all_cuts

end

end OSR.Rubi
