module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules017To036WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `r1114c17` with the condition `b ≠ 0`. -/
def rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion with
    id := rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion.id ++ "Nondegenerate"
    conditions := [] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #17: splitting into two integrals. -/
theorem rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.conditions
      rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.body
        rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.result
      rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  generalize P.pow (c + d * t) n = W1 at *
  generalize P.pow (e + f * t) p = W2 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hz3 : a + b * t = z3 at *
  field_simp
  subst hz1 hz2 hz3
  grind

theorem rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_real : rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_off_all_cuts : rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_complex : rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_04Rule018LinearOverThreeSqrtsOfLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule018LinearOverThreeSqrtsOfLinearExpansion.conditions rubi01_01_01_04Rule018LinearOverThreeSqrtsOfLinearExpansion.body rubi01_01_01_04Rule018LinearOverThreeSqrtsOfLinearExpansion.result rubi01_01_01_04Rule018LinearOverThreeSqrtsOfLinearExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule018LinearOverThreeSqrtsOfLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : I.root (a + b * x) 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (c + d
      * x) 2 * I.root (e + f * x) 2) * h)
  have hn2 : I.root (c + d * x) 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (a + b
      * x) 2 * I.root (e + f * x) 2) * h)
  have hn3 : I.root (a + b * x) 2 * I.root (c + d * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * I.root (c + d * x) 2 = I.root (a + b * x) 2 * I.root (c + d
        * x) 2 by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨⟨H9, ⟨H7, H8⟩, hn3⟩, ⟨⟨H7, H8⟩, H9⟩, H10⟩, ⟨H6, H6⟩, ?_⟩
  have hn4 : I.root (e + f * x) 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (a + b
      * x) 2 * I.root (c + d * x) 2) * h)
  have hs1 := L.root_sq _ H9
  generalize I.root (a + b * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi01_01_01_04Rule018LinearOverThreeSqrtsOfLinearExpansion_holds_real : rubi01_01_01_04Rule018LinearOverThreeSqrtsOfLinearExpansion.HoldsForAllExponents .real := rubi01_01_01_04Rule018LinearOverThreeSqrtsOfLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Rule018LinearOverThreeSqrtsOfLinearExpansion_holds_complex : rubi01_01_01_04Rule018LinearOverThreeSqrtsOfLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule018LinearOverThreeSqrtsOfLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_04Rule019ThreeLinearPowersTimesLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule019ThreeLinearPowersTimesLinearExpansion.conditions rubi01_01_01_04Rule019ThreeLinearPowersTimesLinearExpansion.body rubi01_01_01_04Rule019ThreeLinearPowersTimesLinearExpansion.result rubi01_01_01_04Rule019ThreeLinearPowersTimesLinearExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule019ThreeLinearPowersTimesLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨⟨⟨hp1.1, H9⟩, H10⟩, ⟨H8, H9⟩, H10⟩, ⟨H1, H1⟩, ?_⟩
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize P.pow (e + f * x) p = X3 at *
  field_simp
  ring

theorem rubi01_01_01_04Rule019ThreeLinearPowersTimesLinearExpansion_holds_real : rubi01_01_01_04Rule019ThreeLinearPowersTimesLinearExpansion.HoldsForAllExponents .real := rubi01_01_01_04Rule019ThreeLinearPowersTimesLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Rule019ThreeLinearPowersTimesLinearExpansion_holds_complex : rubi01_01_01_04Rule019ThreeLinearPowersTimesLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule019ThreeLinearPowersTimesLinearExpansion_holds_of_laws InterpretationLaws.complex

/-- Rubi 4.17.3.0 1.1.1.4 #15, with c f - d e ≠ 0. -/
def rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.pow (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h")))) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))))]
  independent := ["a", "b", "m", "c", "d", "n", "g", "h", "e", "f"]
  conditions := [.int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)),
    .gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)]
  priority := 200272
  description := "Rubi 4.17.3.0 1.1.1.4 #15"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#15"

theorem rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.conditions rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.body rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.result rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "g" = g, env "h" = h, env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hn1 : c * f - d * e ≠ 0 := fun h => H7 (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := c * f + -1 * d * e) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c
      * f - d * e) ^ k1) k1 (H7)
      (by ring) (by
      rw [show c * f + -1 * d * e = (c * f - d * e) by ring, ])
  have hz1 : f ^ (k1 + 1) = f ^ k1
      * f := zpow_eq_of_exponent_shift (n := k1) H6 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := f) (e := -n + (k1 : 𝕜) - 1 + n + 2) (r := f ^ k1 * f) (k1 + 1) (H6)
      (by push_cast; ring) (hz1)
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp3 := L.shift (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + 1) (r := (P.pow (c + d * x) n)⁻¹
      * (c + d * x) ^ k1) (-1) k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H8, hp3.1, mul_ne_zero (mul_ne_zero (inv_ne_zero ((L.pow_ne H9))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H9)))) (H10)⟩, ⟨H8, hp3.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H9))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H9)))⟩, ⟨⟨hp2.1, hp4.1⟩, hp1.1⟩, H10⟩, ⟨⟨hp1.1, hp2.1, mul_ne_zero ((zpow_ne_zero k1 H6)) (H6)⟩, hp2.1, mul_ne_zero ((zpow_ne_zero k1 H6)) (H6)⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H9)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx3 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n + (k1 : 𝕜) - 1) = X2 at *
  generalize (c * f - d * e) ^ k1 = X3 at *
  generalize f ^ k1 = X4 at *
  generalize (c + d * x) ^ k1 = X5 at *
  generalize eD1 : e + f * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_real : rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_complex : rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule015TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- Integrate the release rule as printed under its source conditions., with b c - a d ≠ 0. -/
def rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:16"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "p"]
  priority := 174
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#16", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

theorem rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.conditions rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.body rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.result rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : a + b * x ≠ 0 := fun h => H8 (by linear_combination (c + d * x) * h)
  have hn2 : a + b * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c + d * x ≠ 0 := fun h => H8 (by linear_combination (a + b * x) * h)
  have hn4 : c + d * x ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨H7, hn2⟩, H7, hn4⟩, ⟨H6, H6⟩, ?_⟩
  generalize P.pow (e + f * x) p = X1 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * x = D2 at *
  generalize eD3 : c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_real : rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_complex : rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule016LinearPowerTimesLinearOverTwoLinearsExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
