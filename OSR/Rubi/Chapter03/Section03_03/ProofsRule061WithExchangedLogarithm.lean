module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRule061WithExchangedLogarithm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ExchangedLogarithms

@[expose] public section

/-!
# Rubi section 3.3: another term in the logarithm of the new integral

The theorems are in `OSR.Toolkit.ExchangedLogarithms`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected.heads
    rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_exchanged_logarithm
    (.fn "u" (.args [(.var "x")]))
    (.var "a")
    (.var "b")
    (.var "p")
    (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x"))) (.var "m"))) (.var "n")))
    (.app2 .mul (.app2 .mul (.var "K") (.pow (.var "d") (.var "n"))) (.pow (.app2 .add (.var "e")
      (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.var "m") (.var "n")))) {}

theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected.heads
    rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected .complex :=
  holdsOffAllCutsWithHeads_complex_of_exchanged_logarithm
    (.fn "u" (.args [(.var "x")]))
    (.var "a")
    (.var "b")
    (.var "p")
    (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x"))) (.var "m"))) (.var "n")))
    (.app2 .mul (.app2 .mul (.var "K") (.pow (.var "d") (.var "n"))) (.pow (.app2 .add (.var "e")
      (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.var "m") (.var "n")))) {}


theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrectedOverReals_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrectedOverReals.heads rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrectedOverReals .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrectedOverReals.heads], fun E _ =>
    reductionHoldsForAllExponents_of_equal_integrands (by decide) fun env hc v hF => ?_⟩
  have h₁ := hc _ List.mem_cons_self
  have h₂ := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have L := PowerDerivativeLaws.realWithHeads E
  have hd : 0 < env "d" ∨ env "d" ≠ 0 ∧ ∃ k : ℤ, env "n" = k := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed, PowerExtension.realWithHeads] using h₁
  have half : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env
      (.pow (.int 2) (.int (-1))) = 2⁻¹ := by
    refine (L.pow_int _ (-1)).trans ?_
    norm_num [evalWithPowers]
  have h₃ : (∃ k : ℤ, env "n" = k) ∨ (¬∃ k : ℤ, env "m" * 2⁻¹ = k) ∨
      ∃ k : ℤ, env "m" * env "n" * 2⁻¹ = k := by
    rw [← half]
    rcases h₂ with ⟨-, j, hj⟩ | ⟨-, h⟩ | ⟨-, j, hj⟩
    · exact .inl ⟨j, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).1 hj⟩
    · exact .inr (.inl fun ⟨j, hj⟩ => h ⟨j, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 hj⟩)
    · exact .inr (.inr ⟨j, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).1 hj⟩)
  refine logarithmPower_same_value (fun hT => ?_)
    (show DefinedWithPowers _ _ _ (.logarithmPower
      (.fn "u" (.args [(.var "x")])) (.var "a") (.var "b") (.var "p")
      (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2
        .mul (.var "f") (.var "x"))) (.var "m"))) (.var "n")))) from hF)
  simp only [DefinedWithPowers, evalWithPowers, Expr.closed, Bool.and_self, Bool.false_eq_true, false_and, false_or,
    true_and, and_true, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self] at hT ⊢
  obtain ⟨hz, hq⟩ := hT
  obtain ⟨h₄, h₅⟩ := real_power_of_scaled_power hd hz hq h₃
  refine ⟨⟨hd, h₄⟩, ?_⟩
  refine (mul_assoc _ _ _).trans ?_
  exact congrArg (env "c" * ·) h₅

end OSR.Rubi
