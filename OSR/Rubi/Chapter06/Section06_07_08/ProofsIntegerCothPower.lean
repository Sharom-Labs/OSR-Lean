module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules031To036WithPowersOfCothOrTanhOfLinearInLogByRewriting
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # The integer coth rewrite with unrestricted weight exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The identity does not use the nonzero tests; the coth exponent is integer. -/
def rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegerCothPower : CalculusRule :=
  { rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate with
    id := "integration.rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegerCothPower"
    conditions := [.int (.var "p")]
    description := "Integer coth rewrite with unrestricted weight exponent" }

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegerCothPower_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegerCothPower.conditions rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegerCothPower.body rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegerCothPower.result rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegerCothPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegerCothPower, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨k, rfl⟩ := hc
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

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegerCothPower_holds_real : rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegerCothPower.HoldsForAllExponents .real := rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegerCothPower_holds_of_laws LogarithmLaws.real


private def integerCothSample (s : String) : ℝ := if s = "m" ∨ s = "b" then 0 else 1

private theorem integer_coth_instance :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env := integerCothSample
    let r := rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegerCothPower
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧
      ¬ ConditionHoldsWithPowers I P env rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate.conditions[1]! := by
  dsimp only
  simp only [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegerCothPower, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [integerCothSample, FieldInterpretation.real, PowerExtension.real, LogarithmLaws.real, RealFunctions.coth]
  exact .inl (by rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.2 one_pos) (Real.cosh_pos _))

end OSR.Rubi
