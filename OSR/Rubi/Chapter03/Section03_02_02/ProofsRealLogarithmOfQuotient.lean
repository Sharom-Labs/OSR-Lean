module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRule016WithExchangedLogarithm
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ExchangedLogarithms

@[expose] public section
noncomputable section

/-! # A simpler integrand for real logarithmic powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The negative exponent is written explicitly, so no order test is needed. -/
def rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals : CalculusRule := { rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrectedOverReals with
  id := "integration.rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals"
  legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:15"
  body := (.app2 .mul (.fn "w" (.args [(.var "x")])) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.app2 .mul (.int (-1)) (.var "n"))))))) (.var "p")))
  conditions := []
  independent := ["A", "B", "e", "u0", "u1", "n", "v0", "v1", "p"] }

def rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals.heads : List HeadSemantics := []

theorem rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals.heads rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals.heads], fun E _ =>
    reductionHoldsForAllExponents_of_equal_integrands (by decide) fun env _ v hF => ?_⟩
  have L := PowerDerivativeLaws.realWithHeads E
  refine logarithmPower_same_value (fun hT => ?_)
    (show DefinedWithPowers _ _ _ (.logarithmPower
      (.fn "w" (.args [(.var "x")])) (.var "A") (.var "B") (.var "p")
      (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1")
        (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var
        "x"))) (.app2 .mul (.int (-1)) (.var "n"))))) from hF)
  simp only [rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals, rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrectedOverReals, rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, DefinedWithPowers, evalWithPowers, Expr.closed, Bool.and_self, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    true_and, and_true, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, L.pow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT ⊢
  obtain ⟨ha, hb⟩ := hT
  have hb₁ := L.int_defined _ (-1) (L.ne_zero _ _ hb)
  rw [Int.cast_neg, Int.cast_one] at hb₁
  obtain ⟨h₃, h₄⟩ := real_power_of_quotient (add_neg_cancel (env "n")) ha hb
  refine ⟨⟨.inr hb₁, h₃⟩, ?_⟩
  refine (congrArg (env "e" * ·) h₄).trans ?_
  exact (mul_assoc _ _ _).symm

def realLogRule016SampleEnv : String → ℝ
  | "u1" | "v0" => 0
  | "n" => 1 / 2
  | _ => 1

def realLogRule016SampleHeads : HeadInterpretation ℝ := { HeadInterpretation.none with
  fn := fun _ _ => 1
  fnDefined := fun _ _ => True }

theorem rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals_instance :
    (∀ c ∈ rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation realLogRule016SampleHeads)
        (PowerExtension.realWithHeads realLogRule016SampleHeads) realLogRule016SampleEnv c) ∧
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation realLogRule016SampleHeads)
      (PowerExtension.realWithHeads realLogRule016SampleHeads) (Function.update realLogRule016SampleEnv "x" 1) rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals.body ∧
    (∀ i ∈ rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals.integrals,
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation realLogRule016SampleHeads)
        (PowerExtension.realWithHeads realLogRule016SampleHeads) (Function.update realLogRule016SampleEnv "x" 1) i.2) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals, rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrectedOverReals, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, realLogRule016SampleEnv, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Expr.closed]
  · norm_num [rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals, rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrectedOverReals, rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, realLogRule016SampleEnv, realLogRule016SampleHeads,
      Function.update, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      PowerExtension.realWithHeads, Expr.closed]

  · norm_num [rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingExactQuotientOverReals, rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrectedOverReals, rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, realLogRule016SampleEnv, realLogRule016SampleHeads,
      Function.update, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      PowerExtension.realWithHeads, Expr.closed]

end OSR.Rubi
