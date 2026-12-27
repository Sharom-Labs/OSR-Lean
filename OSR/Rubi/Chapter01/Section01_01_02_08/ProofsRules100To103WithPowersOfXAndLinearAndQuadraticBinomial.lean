module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #165: rewriting as the same integral. -/
theorem rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.body rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.conditions rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.body rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.result rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H7, H8, H9⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H7 (by push_cast; ring)
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hb1 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := e * x) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (e * x) 2 * (e ^ k1
      * x ^ k1)) k1 H7
      (by ring) (by rw [hb1])
  have hz1 : e ^ (k1 + 1) = e ^ k1
      * e := zpow_eq_of_exponent_shift (n := k1) H1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := e ^ k1 * e) (k1 + 1) (H1)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := x ^ k1 * x) (k1 + 1) (hn1)
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn3 : I.root (c + d * x) 2 ≠ 0 := fun h => H9 (by linear_combination (a + b * x ^ 2) * h)
  have hn4 : I.root (e * x) 2 * I.root (c + d * x) 2 ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 = I.root (c + d * x) 2 * I.root (e
        * x) 2 by ring]
    exact mul_ne_zero (hn3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))
  have hn5 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (c + d * x) 2 * h)
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H8⟩, hn4⟩, hp3.1, hn6⟩, hp2.1, ?_⟩
  have hx1 : I.root (e * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hs1 := L.root_sq _ hr1
  generalize I.root (e * x) 2 = X1 at *
  generalize e ^ k1 = X2 at *
  generalize x ^ k1 = X3 at *
  generalize I.root (c + d * x) 2 = X4 at *
  have hd_hs1 : x ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : e = X1 ^ 2 / x := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp

theorem rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_real : rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_complex : rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.1.2.8 #162, with b c^2 + a d^2 ≠ 0. -/
def rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:162"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "c")) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["e", "m", "c", "d", "n", "a", "b"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .gt (.var "m") (.int 0),
    .nint (.var "m"),
    .nint (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)]
  priority := 200796
  description := "RUBI 1.1.2.8 #162"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:162" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#162"

theorem rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨-, Hg1, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, H8⟩, ⟨hp1.1, hp2.1⟩, H9⟩, ⟨H6, H6⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : b * c ^ 2 + a * d ^ 2 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.1.2.8 #163, with -a b^(-1) ≥ 0. -/
def rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:163"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .mul (.int (-1)) (.var "x")))) (.int (-1)))))]
  independent := ["e", "c", "d", "a", "b"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 0)]
  priority := 200797
  description := "RUBI 1.1.2.8 #163"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:163" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#163"

theorem rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H7, H8, H9⟩ := hF
  have hr1 : c + d * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨_, H, _⟩ := hy
      exact H) (fun y => by ring) H3
  have hr2 : e * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := 0) (b := e) (f := fun y => e * y)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1
  have hq_1 : b * I.root (-1 * a * b⁻¹) 2 ^ 2 = -a := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)]; field_simp
  have hn1 : x + I.root (-1 * a * b⁻¹) 2 ≠ 0 := fun h => H9 (by
    linear_combination (b * I.root (c + d * x) 2 * (x - I.root (-1 * a * b⁻¹) 2))
        * h + I.root (c + d * x) 2 * hq_1)
  have hn2 : I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + x) ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a
        * b⁻¹) 2 + x) = I.root (c + d * x) 2 * I.root (e * x) 2 * (x + I.root (-1 * a
        * b⁻¹) 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H8 hr1)) ((L.root_ne_zero H7 hr2))) (hn1)
  have hn3 : x - I.root (-1 * a * b⁻¹) 2 ≠ 0 := fun h => H9 (by
    linear_combination (b * I.root (c + d * x) 2 * (x + I.root (-1 * a * b⁻¹) 2))
        * h + I.root (c + d * x) 2 * hq_1)
  have hn4 : I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + -1 * x) ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + -1 * x) = (-1)
        * I.root (c + d * x) 2 * I.root (e * x) 2 * (x - I.root (-1 * a * b⁻¹) 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne_zero H8 hr1))) ((L.root_ne_zero H7 hr2))) (hn3)
  refine ⟨⟨⟨⟨⟨H7, H8⟩, H5, (L.rootDefined_of_nonneg _ Hg1)⟩, hn2⟩, ⟨⟨H7, H8⟩, H5,
      (L.rootDefined_of_nonneg _ Hg1)⟩, hn4⟩, ⟨mul_ne_zero (by norm_num) (H5),
      mul_ne_zero (by norm_num) (H5)⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * b⁻¹) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H5))))
  have hn5 : x ≠ 0 := fun h => hr2 (by linear_combination e * h)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H8 hr1)
  have hx3 : I.root (e * x) 2 ≠ 0 := (L.root_ne_zero H7 hr2)
  have hn6 : I.root (-1 * a * b⁻¹) 2 + x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : I.root (-1 * a * b⁻¹) 2 + -1 * x ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (c + d * x) 2 * h)
  have hn9 : a + b * x ^ 2 ≠ 0 := fun h => hn8 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  have hd1 : x ≠ 0 := hn5
  have hs2 := L.root_sq _ H8
  have hs3 : b * I.root (-1 * a * b⁻¹) 2 ^ 2 = -a := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)]; field_simp
  generalize I.root (e * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (-1 * a * b⁻¹) 2 = X3 at *
  obtain rfl : e = X1 ^ 2 / x := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H1).1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : a = -(b * X3 ^ 2) := by linear_combination hs3
  generalize eD1 : X3 + x = D1 at *
  generalize eD2 : X3 + -1 * x = D2 at *
  generalize eD3 : (-(b * X3 ^ 2)) + b * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
