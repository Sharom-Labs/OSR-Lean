module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules031To036WithPowersOfCothOrTanhOfLinearInLogByRewriting

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def cothLogPowerQuotient : Expr :=
  let t := Expr.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")))
    (.pow (.var "x") (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")))
  .pow (.app2 .mul (.app2 .add t (.int 1)) (.pow (.app2 .add t (.int (-1))) (.int (-1)))) (.var "p")

private theorem coth_log_quotient [CharZero 𝕜] (L : LogarithmLaws I P) {a b d x : 𝕜}
    (hx : I.lnDefined x) (hy : I.fnDefined .coth (d * (a + b * I.ln x))) :
    let t := I.exp (2 * a * d) * P.pow x (2 * b * d)
    P.powDefined x (2 * b * d) ∧ t + -1 ≠ 0 ∧
      (t + 1) * (t + -1)⁻¹ = I.fn .coth (d * (a + b * I.ln x)) := by
  dsimp only
  obtain ⟨hd, hp⟩ := L.pow_eq_exp_mul_ln (2 * b * d) hx
  let y := d * (a + b * I.ln x)
  have ht : I.exp (2 * a * d) * P.pow x (2 * b * d) = I.exp y * I.exp y := by
    rw [hp, ← L.fn.exp_add, ← L.fn.exp_add]
    exact congrArg I.exp (by dsimp [y]; ring)
  have hh := L.fn.exp_ne y
  have hp : I.exp y * I.exp y + 1 = (2 * I.exp y) * I.fn .cosh y := by
    rw [L.fn.cosh_exp]; field_simp
  have hm : I.exp y * I.exp y + -1 = (2 * I.exp y) * I.fn .sinh y := by
    rw [L.fn.sinh_exp]; field_simp; ring
  rw [ht, hp, hm, L.fn.coth_eq]
  have hs := L.fn.coth_ne _ hy
  refine ⟨hd, mul_ne_zero (mul_ne_zero two_ne_zero hh) hs, ?_⟩
  dsimp [y] at *
  field_simp

/-- Keeping the quotient under one power preserves the original power's domain. -/
def rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower : CalculusRule := { rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate with
  id := "integration.rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:28"
  conditions := []
  integrals := [("I1", cothLogPowerQuotient)] }

theorem rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower.conditions rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower.body rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower.result rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate, cothLogPowerQuotient,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hF ⊢
  obtain ⟨⟨hx, hy⟩, hp⟩ := hF
  obtain ⟨hd, hn, hv⟩ := coth_log_quotient L hx hy
  rw [hv]
  exact ⟨⟨⟨hd, hd, hn⟩, hp⟩, rfl⟩

theorem rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower_holds_real : rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower.HoldsForAllExponents .real :=
  rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower_holds_of_laws LogarithmLaws.real

/-- Keeping the quotient under one power preserves the original power's domain. -/
def rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower : CalculusRule := { rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate with
  id := "integration.rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:32"
  conditions := []
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) cothLogPowerQuotient))] }

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower.conditions rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower.body rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower.result rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate, cothLogPowerQuotient,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hF ⊢
  obtain ⟨he, ⟨hx, hy⟩, hp⟩ := hF
  obtain ⟨hd, hn, hv⟩ := coth_log_quotient L hx hy
  rw [hv]
  exact ⟨⟨he, ⟨hd, hd, hn⟩, hp⟩, rfl⟩

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower_holds_real : rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower.HoldsForAllExponents .real :=
  rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower_holds_of_laws LogarithmLaws.real

end

/-- Both powers are defined here, including the zero-order weight. -/
def cothLogQuotientSample (b : ℝ) : String → ℝ
  | "m" => 0
  | "b" => b
  | _ => 1

private theorem cothLogQuotientSample_hyperbolic :
    FieldInterpretation.real.fnDefined .coth 1 ∧
      PowerExtension.real.powDefined (FieldInterpretation.real.fn .coth 1) 1 := by
  have hs := Real.sinh_pos_iff.2 (show (1 : ℝ) > 0 by norm_num)
  refine ⟨ne_of_gt hs, Or.inl ?_⟩
  rw [LogarithmLaws.real.fn.coth_eq]
  exact mul_pos (Real.cosh_pos _) (inv_pos.2 hs)

theorem rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower_instance :
    (∀ c ∈ rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real (cothLogQuotientSample 0) c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update (cothLogQuotientSample 0) "x" 1) rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower.body ∧
    ¬ (∀ c ∈ rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real (cothLogQuotientSample 0) c) := by
  refine ⟨by simp [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower], ?_, ?_⟩
  · have hln : FieldInterpretation.real.lnDefined 1 := by change (0 : ℝ) < 1; norm_num
    simpa [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingQuotientPower, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate, DefinedWithPowers, evalWithPowers, Function.update, cothLogQuotientSample,
      hln] using cothLogQuotientSample_hyperbolic
  · intro h
    have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingNondegenerate])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, cothLogQuotientSample] at h0

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower_instance :
    (∀ c ∈ rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real (cothLogQuotientSample 1) c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update (cothLogQuotientSample 1) "x" 1) rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower.body ∧
    ¬ (∀ c ∈ rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real (cothLogQuotientSample 1) c) := by
  refine ⟨by simp [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower], ?_, ?_⟩
  · have hln : FieldInterpretation.real.lnDefined 1 := by change (0 : ℝ) < 1; norm_num
    have hweight : PowerExtension.real.powDefined 1 0 := Or.inl (by norm_num)
    simpa [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingQuotientPower, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate, DefinedWithPowers, evalWithPowers, Function.update, cothLogQuotientSample,
      hln, hweight, show FieldInterpretation.real.ln 1 = 0 from Real.log_one] using cothLogQuotientSample_hyperbolic
  · intro h
    have h0 := h (.ne (.var "m") (.int 0)) (by simp [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingNondegenerate])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, cothLogQuotientSample] at h0

end OSR.Rubi
