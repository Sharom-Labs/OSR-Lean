module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.LinearCombinationFunctions
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: proofs (core v2 layout, docs/core-v2.md) -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.conditions rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.body rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.result rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨h1, -⟩, h2⟩ := hF
  have p1 := L.pow_eq_exp_mul_ln (2 * b * d) h1
  have h3 : I.exp (2 * a * d) * P.pow x (2 * b * d) =
      I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) := by
    rw [p1.2, ← L.fn.exp_add, ← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have h4 := L.one_add_pos _ (L.lt_mul _ _ (L.exp_pos (d * (a + b * I.ln x)))
    (L.exp_pos (d * (a + b * I.ln x))))
  have h5 := (L.root_of_pos _ h4).2
  have h6 : -1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) =
      (1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x))) *
        I.fn .tanh (d * (a + b * I.ln x)) := by
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    rw [L.fn.tanh_eq, L.fn.sinh_exp, L.fn.cosh_exp]
    generalize I.exp (d * (a + b * I.ln x)) = X at *
    rw [show (X + X⁻¹) * 2⁻¹ = (1 + X * X) * (X⁻¹ * 2⁻¹) by field_simp; ring, mul_inv]
    have h8 : 1 + X ^ 2 ≠ 0 := by rwa [pow_two]
    field_simp
    ring
  have h7 := L.scale_mul _ _ p (.inr h4) h5 h2
  obtain ⟨h8, -, h9⟩ := L.scale _ _ p (.inr h4) h7
  have h10 := L.pow_ne h8
  rw [h3, h6, h9]
  refine ⟨⟨⟨p1.1, h7⟩, ⟨p1.1, h8⟩, h10⟩, ?_⟩
  generalize P.pow (1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x))) p = D at *
  field_simp

theorem rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.conditions rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.body rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.result rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨h0, ⟨h1, -⟩, h2⟩ := hF
  have p1 := L.pow_eq_exp_mul_ln (2 * b * d) h1
  have h3 : I.exp (2 * a * d) * P.pow x (2 * b * d) =
      I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) := by
    rw [p1.2, ← L.fn.exp_add, ← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have h4 := L.one_add_pos _ (L.lt_mul _ _ (L.exp_pos (d * (a + b * I.ln x)))
    (L.exp_pos (d * (a + b * I.ln x))))
  have h5 := (L.root_of_pos _ h4).2
  have h6 : -1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) =
      (1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x))) *
        I.fn .tanh (d * (a + b * I.ln x)) := by
    have h7 := L.fn.exp_ne (d * (a + b * I.ln x))
    rw [L.fn.tanh_eq, L.fn.sinh_exp, L.fn.cosh_exp]
    generalize I.exp (d * (a + b * I.ln x)) = X at *
    rw [show (X + X⁻¹) * 2⁻¹ = (1 + X * X) * (X⁻¹ * 2⁻¹) by field_simp; ring, mul_inv]
    have h8 : 1 + X ^ 2 ≠ 0 := by rwa [pow_two]
    field_simp
    ring
  have h7 := L.scale_mul _ _ p (.inr h4) h5 h2
  obtain ⟨h8, -, h9⟩ := L.scale _ _ p (.inr h4) h7
  have h10 := L.pow_ne h8
  rw [h3, h6, h9]
  refine ⟨⟨⟨h0, p1.1, h7⟩, ⟨p1.1, h8⟩, h10⟩, ?_⟩
  generalize P.pow (1 + I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x))) p = D at *
  field_simp

/-- RUBI 6.7.8 #28, with p ∈ ℤ. -/
def rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate : CalculusRule where
  id := "integration.rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:28"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app1 .coth (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["d", "a", "b", "p"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.var "p")]
  priority := 206870
  description := "RUBI 6.7.8 #28"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:28" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#28"

theorem rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate.conditions rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate.body rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate.result rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, -, -, k, rfl⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have p1 := L.pow_eq_exp_mul_ln (2 * b * d) h1
  have h5 : I.exp (2 * a * d) * P.pow x (2 * b * d) =
      I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) := by
    rw [p1.2, ← L.fn.exp_add, ← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have hs := L.fn.coth_ne _ h2
  have h4 := L.pow.ne_zero _ _ h3
  rw [L.fn.coth_eq] at h4
  have hch := left_ne_zero_of_mul h4
  have h6 := L.fn.exp_ne (d * (a + b * I.ln x))
  have e1 : -1 + -1 * I.exp (2 * a * d) * P.pow x (2 * b * d) =
      -(2 * I.exp (d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [mul_assoc, h5, L.fn.cosh_exp]; field_simp; ring
  have e2 : 1 + -1 * I.exp (2 * a * d) * P.pow x (2 * b * d) =
      -(2 * I.exp (d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [mul_assoc, h5, L.fn.sinh_exp]; field_simp; ring
  have h0 := neg_ne_zero.2 (mul_ne_zero two_ne_zero h6)
  have h7 := mul_ne_zero h0 hch
  have h8 := mul_ne_zero h0 hs
  rw [e1, e2, L.fn.coth_eq]
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h7 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h8 rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  rw [p2.2, p3.2, p4.2]
  refine ⟨⟨⟨p1.1, p2.1⟩, ⟨p1.1, p3.1⟩, zpow_ne_zero k h8⟩, ?_⟩
  rw [mul_zpow, mul_zpow _ (I.fn .sinh _), mul_zpow _ (I.fn .sinh _)⁻¹, inv_zpow]
  have h9 := zpow_ne_zero k h0
  have h10 := zpow_ne_zero k hs
  field_simp

theorem rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate_holds_real : rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate.HoldsForAllExponents .real := rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate_holds_of_laws LogarithmLaws.real

/-- RUBI 6.7.8 #32, with p ∈ ℤ. -/
def rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate : CalculusRule where
  id := "integration.rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .coth (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))) (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d"))))) (.var "p")) (.int (-1)))))]
  independent := ["e", "m", "d", "a", "b", "p"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.var "p")]
  priority := 206874
  description := "RUBI 6.7.8 #32"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:32" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#32"

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate.conditions rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate.body rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate.result rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨-, -, -, -, -, k, rfl⟩ := hc
  obtain ⟨he, ⟨h1, h2⟩, h3⟩ := hF
  have p1 := L.pow_eq_exp_mul_ln (2 * b * d) h1
  have h5 : I.exp (2 * a * d) * P.pow x (2 * b * d) =
      I.exp (d * (a + b * I.ln x)) * I.exp (d * (a + b * I.ln x)) := by
    rw [p1.2, ← L.fn.exp_add, ← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have hs := L.fn.coth_ne _ h2
  have h4 := L.pow.ne_zero _ _ h3
  rw [L.fn.coth_eq] at h4
  have hch := left_ne_zero_of_mul h4
  have h6 := L.fn.exp_ne (d * (a + b * I.ln x))
  have e1 : -1 + -1 * I.exp (2 * a * d) * P.pow x (2 * b * d) =
      -(2 * I.exp (d * (a + b * I.ln x))) * I.fn .cosh (d * (a + b * I.ln x)) := by
    rw [mul_assoc, h5, L.fn.cosh_exp]; field_simp; ring
  have e2 : 1 + -1 * I.exp (2 * a * d) * P.pow x (2 * b * d) =
      -(2 * I.exp (d * (a + b * I.ln x))) * I.fn .sinh (d * (a + b * I.ln x)) := by
    rw [mul_assoc, h5, L.fn.sinh_exp]; field_simp; ring
  have h0 := neg_ne_zero.2 (mul_ne_zero two_ne_zero h6)
  have h7 := mul_ne_zero h0 hch
  have h8 := mul_ne_zero h0 hs
  rw [e1, e2, L.fn.coth_eq]
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h7 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h8 rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  rw [p2.2, p3.2, p4.2]
  refine ⟨⟨⟨he, p1.1, p2.1⟩, ⟨p1.1, p3.1⟩, zpow_ne_zero k h8⟩, ?_⟩
  rw [mul_zpow, mul_zpow _ (I.fn .sinh _), mul_zpow _ (I.fn .sinh _)⁻¹, inv_zpow]
  have h9 := zpow_ne_zero k h0
  have h10 := zpow_ne_zero k hs
  field_simp

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate_holds_real : rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate.HoldsForAllExponents .real := rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate_holds_of_laws LogarithmLaws.real

end

end OSR.Rubi
