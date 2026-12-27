module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRule016WithExchangedLogarithm
public import OSR.Toolkit.ExchangedLogarithms
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section

/-!
# Rubi section 3.2.2: another term in the logarithm of the new integral

The theorems are in `OSR.Toolkit.ExchangedLogarithms`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrected.heads
    rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_exchanged_logarithm
    (.fn "w" (.args [(.var "x")]))
    (.var "A")
    (.var "B")
    (.var "p")
    (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1")
      (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var
      "x"))) (.var "mn")))
    (.app2 .mul (.var "K") (.pow (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1")
      (.var "x"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int
      (-1)))) (.var "n"))) {}

theorem rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrected.heads
    rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_exchanged_logarithm
    (.fn "w" (.args [(.var "x")]))
    (.var "A")
    (.var "B")
    (.var "p")
    (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1")
      (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var
      "x"))) (.var "mn")))
    (.app2 .mul (.var "K") (.pow (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1")
      (.var "x"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int
      (-1)))) (.var "n"))) {}

theorem rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrectedOverReals_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrectedOverReals.heads rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrectedOverReals .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrectedOverReals.heads], fun E _ =>
    reductionHoldsForAllExponents_of_equal_integrands (by decide) fun env hc v hF => ?_⟩
  have h₁ := hc _ List.mem_cons_self
  have h₂ : env "n" + env "mn" = 0 := by simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using h₁
  have L := PowerDerivativeLaws.realWithHeads E
  refine logarithmPower_same_value (fun hT => ?_)
    (show DefinedWithPowers _ _ _ (.logarithmPower
      (.fn "w" (.args [(.var "x")])) (.var "A") (.var "B") (.var "p")
      (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1")
        (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var
        "x"))) (.var "mn")))) from hF)
  simp only [DefinedWithPowers, evalWithPowers, Expr.closed, Bool.and_self, Bool.false_eq_true, false_and, false_or,
    true_and, and_true, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, L.pow_neg_one, Int.cast_neg, Int.cast_one] at hT ⊢
  obtain ⟨ha, hb⟩ := hT
  have hb₁ := L.int_defined _ (-1) (L.ne_zero _ _ hb)
  rw [Int.cast_neg, Int.cast_one] at hb₁
  obtain ⟨h₃, h₄⟩ := real_power_of_quotient h₂ ha hb
  refine ⟨⟨.inr hb₁, h₃⟩, ?_⟩
  refine (congrArg (env "e" * ·) h₄).trans ?_
  exact (mul_assoc _ _ _).symm

end OSR.Rubi
