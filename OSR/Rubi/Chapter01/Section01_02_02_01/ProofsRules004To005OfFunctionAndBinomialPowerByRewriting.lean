module

public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsSqrtQuarticSubstitutionComplex -- shake: keep (export reads the proof through this layout module)
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hq1, hq2, -, ⟨k, hk⟩, hu, -, he, -, -, -, -, hc0⟩ := hc
  obtain ⟨⟨h1, h2⟩, ⟨-, h3⟩, h4⟩ := hF
  have hx := L.pow.ne_zero _ _ h2
  have p0 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 h1 rfl (by push_cast; ring)
    (by simp)
  rw [p0.2] at h4 ⊢
  have h5 := L.pow.ne_zero _ _ h4
  generalize P.pow x n = X at *
  have hq3 : c * d ^ 2 = a
      * e ^ 2 := mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : 𝕜) ≠ 0) hc0) (by
    linear_combination (2 * c * d + b * e) * hq2 + e ^ 2 * hq1)
  have e1 : (a + b * X + c * X ^ 2) * e ^ 2 = c * (d + e * X) ^ 2 := by
    linear_combination -hq3 - e * X * hq2
  obtain rfl : q = 2 * (k : 𝕜) := by linear_combination 2 * hk
  have p1 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (r := (e ^ (2 : ℕ)) ^ k) (2
      * k) he (by push_cast; ring) (by exact_mod_cast zpow_mul e 2 k)
  have p2 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (r := ((d + e * X) ^ (2 : ℕ)) ^ k) (2
      * k) hx (by push_cast; ring) (by exact_mod_cast zpow_mul (d + e * X) 2 k)
  have p3 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p4 := L.shift (e := p + 2 * (k : 𝕜) * 2⁻¹) 1 k h4 rfl (by push_cast; ring) rfl
  have h6 := zpow_ne_zero k hc0
  rw [p1.2, p2.2, p3.2, p4.2, zpow_one]
  refine ⟨⟨⟨h1, p0.1⟩, p4.1⟩, ⟨p1.1, p3.1, h6⟩, ?_⟩
  have e2 : (e ^ 2) ^ k * (a + b * X + c * X ^ 2) ^ k = c ^ k * ((d + e * X) ^ 2) ^ k := by
    rw [← mul_zpow, ← mul_zpow, ← e1, mul_comm]
  generalize ((d + e * X) ^ 2) ^ k = s at *
  generalize (a + b * X + c * X ^ 2) ^ k = t at *
  generalize c ^ k = r at *
  generalize P.pow (a + b * X + c * X ^ 2) p = w at *
  field_simp
  linear_combination w * e2

theorem rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_off_all_cuts : rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsOffAllCuts .complex := rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_01Rule004FunctionTimesBinomialPowerTimesTrinomialPowerRewriting_holds_off_all_cuts

end

end OSR.Rubi

/-! ### Corrected rules that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The condition n2 = 2 n is added, which the result assumes, and n, n2, and q are free of x, as in 1.2.2.1 #4. -/
def rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected : CalculusRule where
  id := "integration.rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.var "c") (.app2 .mul (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))))))]
  independent := ["d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 202177
  description := "Rubi 4.17.3.0 1.2.2.1 #5"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m#5"

/-- The heads `rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads : List HeadSemantics := []

theorem rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.conditions rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.body
      rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.result rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, hb, hd, ⟨k, hk⟩, hc0, he⟩ := hc
  obtain ⟨⟨hu, hx, hE⟩, hx2, hT⟩ := hF
  have hq : q = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk
  have hE0 := L.pow.ne_zero _ _ hE
  have h2 := L.pow_two_mul hx
  have e1 := L.pow_eq_of_zpow_eq (e := q) (2 * k + 1) hE0 hq rfl
  have e2 := L.pow_eq_of_zpow_eq (e := q + -1 * 1) (2 * k) he (by rw [hq]; push_cast; ring) rfl
  have e3 := L.pow_eq_of_zpow_eq (e := (q + -1 * 1) * 2⁻¹) k hc0 hk rfl
  have e4 := L.shift 1 k hT rfl (e := p + (q + -1 * 1) * 2⁻¹) (by rw [hk]; push_cast; ring) rfl
  have hck : c ^ k ≠ 0 := zpow_ne_zero k hc0
  refine ⟨⟨⟨hu, hx⟩, hx2, e4.1⟩, ⟨e2.1, e3.1, by rw [e3.2]; exact hck⟩, ?_⟩
  rw [e1.2, e2.2, e3.2, e4.2, zpow_one, h2]
  generalize P.pow x n = X at *
  have h4 : c * d ^ 2 = a * e ^ 2 := by
    refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : 𝕜) ≠ 0) hc0) ?_
    linear_combination (2 * c * d + b * e) * hd + e ^ 2 * hb
  have h5 : e ^ 2 * (a + b * X + c * X ^ 2) = c * (d + e * X) ^ 2 := by
    linear_combination -h4 - e * X * hd
  have h6 : e ^ (2 * k) * (a + b * X + c * X ^ 2) ^ k = c ^ k * (d + e * X) ^ (2 * k) := by
    rw [zpow_mul, zpow_mul, zpow_ofNat, zpow_ofNat, ← mul_zpow, ← mul_zpow]
    exact congrArg (· ^ k) h5
  rw [zpow_add_one₀ hE0]
  generalize P.pow (a + b * X + c * X ^ 2) p = V
  generalize (a + b * X + c * X ^ 2) ^ k = T at h6 ⊢
  generalize (d + e * X) ^ (2 * k) = D at h6 ⊢
  generalize e ^ (2 * k) = G at h6 ⊢
  field_simp
  linear_combination (I.ext.fn "u" [x] * V) * h6

theorem rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads], fun E _ => rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected.heads], fun E _ => rubi01_02_02_01Rule005FunctionTimesBinomialPowerTimesPowerOfXPowerSumRewritingCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
