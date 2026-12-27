module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules018To028WithPowersOfCoshOrSinhOfLinearInLogOfX
public import OSR.Toolkit.BasePowers
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `t (c x ^ n) ^ k / (2 x ^ (n k))` is a constant for an integer `k`. -/
theorem Section06_07_08.hasDerivAt_monomial_power_ratio_zero (L : InterpretationLaws I P) {c n x : 𝕜} (k : ℤ) (t : 𝕜) (h : P.powDefined x n) (hc : c ≠ 0) :
    P.powDefined (c * P.pow x n) k ∧ P.powDefined x (k * n) ∧ P.pow x (k * n) ≠ 0 ∧
      HasDerivAt (fun w => t * P.pow (c * P.pow w n) k * ((P.pow w (k * n))⁻¹ * 2⁻¹)) 0 x := by
  have h0 := L.alg.ne_zero _ _ h
  have h1 := L.alg.mul_int x n k h
  rw [mul_comm] at h1
  refine ⟨L.pow.int_defined _ k (mul_ne_zero hc h0), h1.1, L.alg.ne_zero _ _ h1.1, ?_⟩
  refine (hasDerivAt_const x (t * c ^ k * 2⁻¹)).congr_of_eventuallyEq ?_
  filter_upwards [L.pow.defined_nhds _ _ h] with w hw
  have h2 := (L.alg.mul_int w n k hw).2
  rw [mul_comm] at h2
  rw [h2, L.pow.pow_int, mul_zpow]
  have := zpow_ne_zero k (L.alg.ne_zero _ _ hw)
  field_simp

theorem rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (X : PowEqExpMulLnLaw I P)
    (H : ∀ u, I.lnDefined u → u ≠ 0) : ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate.conditions
        rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate.body rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate.result rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate.integrals := by
  refine reductionHoldsForAllExponents_of_two_locally_constant_weights (by decide) (by decide) (by decide)
      (by decide) fun env hc x hF => ?_
  have hb := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp only [rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate, logarithmPowerTimesSinhOfLogarithmRuleNondegenerate, logarithmPowerTimesHyperbolicOfLogarithmRuleNondegenerate,
      logarithmPowerTimesHyperbolicOfLogarithmRule, logarithmPowerTimesHyperbolicOfLogarithm, hyperbolicOfLogarithmExpansionResult, hyperbolicOfLogarithmExpansionIntegrands,
      xPowerTimesLogarithmPower, hyperbolicOfLogarithmExpansionCoefficient, xPowerOfSignedBTimesDTimesN, signedBTimesD,
      negativeIfElseSelf, powerQOfHTimesLogarithmTerm, dTimesAPlusBTimesLogarithm, cTimesXPowerN,
      xPowerN, conditionBTimesDIsInteger, Toolkit.productExpression, Toolkit.sumExpression,
      powerExpression, Toolkit.logarithmExpression, Toolkit.exponentialExpression, variableExpression,
      Toolkit.integerNegativeOne, L.evalWithPowers_eq_exprValue_and_defined_iff] at hb hF ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hb hF ⊢
  clear hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "h" = h, env "m" = m, env "n" = n, env "q" = q at *
  obtain ⟨k, hk⟩ := hb
  obtain ⟨⟨hm, hq⟩, ⟨hn, hl⟩, -⟩ := hF
  have hW := H _ hl
  have hc := left_ne_zero_of_mul hW
  have ea : d * (a + b * I.ln (c * P.pow x n)) = a * d + k * I.ln (c * P.pow x n) := by
    rw [← hk]; ring
  have e1 := X _ (k : 𝕜) hl
  have w1 := Section06_07_08.hasDerivAt_monomial_power_ratio_zero L k (I.exp (a * d)) hn hc
  have w2 := Section06_07_08.hasDerivAt_monomial_power_ratio_zero L (-k) (I.exp (-(a * d))) hn hc
  have z1 := zpow_ne_zero k hW
  push_cast at w2
  rw [hk]
  simp only [← neg_mul] at w2 ⊢
  refine ⟨⟨⟨⟨hn, w2.1⟩, w2.2.1, w2.2.2.1⟩, ⟨⟨hn, w1.1⟩, w1.2.1, w1.2.2.1⟩, ⟨w2.2.1, hm, hq⟩,
      w1.2.1, hm, hq⟩, ?_,
    by simpa using w2.2.2.2.fun_neg, w1.2.2.2⟩
  have r1 := w1.2.2.1
  have r2 := w2.2.2.1
  have e2 : P.pow (c * P.pow x n) (-(k : 𝕜)) = (P.pow (c * P.pow x n) k)⁻¹ := by
    have := L.pow.pow_int (c * P.pow x n) (-k)
    push_cast at this
    rw [this, L.pow.pow_int, zpow_neg]
  rw [ea, L.fn.sinh_exp, L.fn.exp_add, ← e1, neg_mul a d, L.fn.exp_neg, e2]
  have r3 := L.fn.exp_ne (a * d)
  rw [L.pow.pow_int]
  rw [neg_mul (k : 𝕜) n] at r2 ⊢
  field_simp
  ring

theorem rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate_holds_real : rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate.HoldsForAllExponents .real :=
    rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate_holds_of_laws InterpretationLaws.real PowEqExpMulLnLaw.real fun _ h => ne_of_gt h

theorem rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate_holds_complex : rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate_holds_of_laws InterpretationLaws.complex PowEqExpMulLnLaw.complex fun _ h => h

theorem rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (X : PowEqExpMulLnLaw I P)
    (H : ∀ u, I.lnDefined u → u ≠ 0) : ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate.conditions
        rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate.body rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate.result rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate.integrals := by
  refine reductionHoldsForAllExponents_of_two_locally_constant_weights (by decide) (by decide) (by decide)
      (by decide) fun env hc x hF => ?_
  have hb := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp only [rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate, logarithmPowerTimesCoshOfLogarithmRuleNondegenerate, logarithmPowerTimesHyperbolicOfLogarithmRuleNondegenerate,
      logarithmPowerTimesHyperbolicOfLogarithmRule, logarithmPowerTimesHyperbolicOfLogarithm, hyperbolicOfLogarithmExpansionResult, hyperbolicOfLogarithmExpansionIntegrands,
      xPowerTimesLogarithmPower, hyperbolicOfLogarithmExpansionCoefficient, xPowerOfSignedBTimesDTimesN, signedBTimesD,
      negativeIfElseSelf, powerQOfHTimesLogarithmTerm, dTimesAPlusBTimesLogarithm, cTimesXPowerN,
      xPowerN, conditionBTimesDIsInteger, Toolkit.productExpression, Toolkit.sumExpression,
      powerExpression, Toolkit.logarithmExpression, Toolkit.exponentialExpression, variableExpression,
      Toolkit.integerNegativeOne, L.evalWithPowers_eq_exprValue_and_defined_iff] at hb hF ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hb hF ⊢
  clear hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "h" = h, env "m" = m, env "n" = n, env "q" = q at *
  obtain ⟨k, hk⟩ := hb
  obtain ⟨⟨hm, hq⟩, ⟨hn, hl⟩, -⟩ := hF
  have hW := H _ hl
  have hc := left_ne_zero_of_mul hW
  have ea : d * (a + b * I.ln (c * P.pow x n)) = a * d + k * I.ln (c * P.pow x n) := by
    rw [← hk]; ring
  have e1 := X _ (k : 𝕜) hl
  have w1 := Section06_07_08.hasDerivAt_monomial_power_ratio_zero L k (I.exp (a * d)) hn hc
  have w2 := Section06_07_08.hasDerivAt_monomial_power_ratio_zero L (-k) (I.exp (-(a * d))) hn hc
  have z1 := zpow_ne_zero k hW
  push_cast at w2
  rw [hk]
  simp only [← neg_mul] at w2 ⊢
  refine ⟨⟨⟨⟨hn, w2.1⟩, w2.2.1, w2.2.2.1⟩, ⟨⟨hn, w1.1⟩, w1.2.1, w1.2.2.1⟩, ⟨w2.2.1, hm, hq⟩,
      w1.2.1, hm, hq⟩, ?_,
    w2.2.2.2, w1.2.2.2⟩
  have r1 := w1.2.2.1
  have r2 := w2.2.2.1
  have e2 : P.pow (c * P.pow x n) (-(k : 𝕜)) = (P.pow (c * P.pow x n) k)⁻¹ := by
    have := L.pow.pow_int (c * P.pow x n) (-k)
    push_cast at this
    rw [this, L.pow.pow_int, zpow_neg]
  rw [ea, L.fn.cosh_exp, L.fn.exp_add, ← e1, neg_mul a d, L.fn.exp_neg, e2]
  have r3 := L.fn.exp_ne (a * d)
  rw [L.pow.pow_int]
  rw [neg_mul (k : 𝕜) n] at r2 ⊢
  field_simp
  ring

theorem rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate_holds_real : rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate.HoldsForAllExponents .real :=
    rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate_holds_of_laws InterpretationLaws.real PowEqExpMulLnLaw.real fun _ h => ne_of_gt h

theorem rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate_holds_complex : rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate_holds_of_laws InterpretationLaws.complex PowEqExpMulLnLaw.complex fun _ h => h

end OSR.Rubi
