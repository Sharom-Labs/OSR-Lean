module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRule061WithExchangedLogarithm
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ExchangedLogarithms

@[expose] public section
noncomputable section

/-! # A simpler integrand for real logarithmic powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def realLogScaledPowerParity : Condition :=
  .or (.int (.var "n")) (.or (.nint (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))
    (.int (.app2 .mul (.app2 .mul (.var "m") (.var "n")) (.pow (.int 2) (.int (-1))))))

/-- The parity test is unnecessary if the affine base is a positive constant. -/
def rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals : CalculusRule := { rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrectedOverReals with
  id := "integration.rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals"
  legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:50"
  conditions := [.defined (.pow (.var "d") (.var "n")),
    .or realLogScaledPowerParity (.eq (.var "f") (.int 0)),
    .or realLogScaledPowerParity (.gt (.var "e") (.int 0))] }

def rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals.heads : List HeadSemantics := []

theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals.heads rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals.heads], fun E _ =>
    reductionHoldsForAllExponents_of_equal_integrands (by decide) fun env hc v hF => ?_⟩
  have h₁ := hc _ List.mem_cons_self
  have hf := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have he := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hCases : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env realLogScaledPowerParity ∨ env "f" = 0 ∧ 0 < env "e" := by
    rcases hf with h | h
    · exact .inl h
    rcases he with h' | h'
    · exact .inl h'
    · exact .inr ⟨by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h,
        by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
          FieldInterpretation.withHeadInterpretation] using h'⟩
  have L := PowerDerivativeLaws.realWithHeads E
  have hd : 0 < env "d" ∨ env "d" ≠ 0 ∧ ∃ k : ℤ, env "n" = k := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed, PowerExtension.realWithHeads] using h₁
  have half : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env
      (.pow (.int 2) (.int (-1))) = 2⁻¹ := by
    refine (L.pow_int _ (-1)).trans ?_
    norm_num [evalWithPowers]
  refine logarithmPower_same_value (fun hT => ?_)
    (show DefinedWithPowers _ _ _ (.logarithmPower
      (.fn "u" (.args [(.var "x")])) (.var "a") (.var "b") (.var "p")
      (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2
        .mul (.var "f") (.var "x"))) (.var "m"))) (.var "n")))) from hF)
  simp only [rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals, rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrectedOverReals, rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting, DefinedWithPowers, evalWithPowers, Expr.closed, Bool.and_self, Bool.false_eq_true, false_and, false_or,
    true_and, and_true, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self] at hT ⊢
  obtain ⟨hz, hq⟩ := hT
  have hf : (0 < env "e" + env "f" * v ∨ env "e" + env "f" * v ≠ 0 ∧
      ∃ k : ℤ, env "m" * env "n" = k) ∧
      env "d" ^ env "n" * (env "e" + env "f" * v) ^ (env "m" * env "n") =
        (env "d" * (env "e" + env "f" * v) ^ env "m") ^ env "n" := by
    rcases hCases with h₂ | ⟨hf₀, he₀⟩
    · have h₃ : (∃ k : ℤ, env "n" = k) ∨ (¬∃ k : ℤ, env "m" * 2⁻¹ = k) ∨
          (∃ k : ℤ, env "m" * env "n" * 2⁻¹ = k) := by
        rw [← half]
        rcases h₂ with ⟨-, j, hj⟩ | ⟨-, h⟩ | ⟨-, j, hj⟩
        · exact .inl ⟨j, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).1 hj⟩
        · exact .inr (.inl fun ⟨j, hj⟩ => h ⟨j, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 hj⟩)
        · exact .inr (.inr ⟨j, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).1 hj⟩)
      exact real_power_of_scaled_power hd hz hq h₃
    · have hz₀ : 0 < env "e" + env "f" * v := by simpa [hf₀] using he₀
      exact ⟨.inl hz₀, real_power_of_scaled_power_of_pos hd hz₀⟩
  obtain ⟨h₄, h₅⟩ := hf
  refine ⟨⟨hd, h₄⟩, ?_⟩
  refine (mul_assoc _ _ _).trans ?_
  exact congrArg (env "c" * ·) h₅

def realLogRule061SampleEnv : String → ℝ
  | "f" => 0
  | "m" => 2
  | "n" => 1 / 4
  | _ => 1

def realLogRule061SampleHeads : HeadInterpretation ℝ := { HeadInterpretation.none with
  fn := fun _ _ => 1
  fnDefined := fun _ _ => True }

theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals_instance :
    (∀ c ∈ rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation realLogRule061SampleHeads)
        (PowerExtension.realWithHeads realLogRule061SampleHeads) realLogRule061SampleEnv c) ∧
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation realLogRule061SampleHeads)
      (PowerExtension.realWithHeads realLogRule061SampleHeads) (Function.update realLogRule061SampleEnv "x" 1) rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals.body ∧
    (∀ i ∈ rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals.integrals,
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation realLogRule061SampleHeads)
        (PowerExtension.realWithHeads realLogRule061SampleHeads) (Function.update realLogRule061SampleEnv "x" 1) i.2) := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals, rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrectedOverReals, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, realLogRule061SampleEnv, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Expr.closed]
  · norm_num [rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals, rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrectedOverReals, rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, realLogRule061SampleEnv, realLogRule061SampleHeads,
      Function.update, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      PowerExtension.realWithHeads, Expr.closed]

  · norm_num [rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingIncludingPositiveConstantOverReals, rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrectedOverReals, rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, realLogRule061SampleEnv, realLogRule061SampleHeads,
      Function.update, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      PowerExtension.realWithHeads, Expr.closed]

/-- The sample lies outside the previous parity test (`n = m n / 2 = 1/4`). -/
theorem real_log_scaled_power_sample_fails_parity :
    ¬ ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation realLogRule061SampleHeads)
      (PowerExtension.realWithHeads realLogRule061SampleHeads) realLogRule061SampleEnv realLogScaledPowerParity := by
  let I := FieldInterpretation.real.withHeadInterpretation realLogRule061SampleHeads
  have h (k : ℤ) : (1 / 4 : ℝ) ≠ (k : ℝ) := by
    intro hk
    have h₁ : 0 < (k : ℝ) := by linarith
    have h₂ : (k : ℝ) < 1 := by linarith
    have h₃ : (0 : ℤ) < k := by exact_mod_cast h₁
    have h₄ : k < (1 : ℤ) := by exact_mod_cast h₂
    omega
  have h1 : I.toInt? 1 = some 1 := (I.toInt?_eq _ _).2 (by norm_num)
  norm_num [realLogScaledPowerParity, realLogRule061SampleEnv, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads, Expr.closed, h1,
    Real.rpow_neg_one]
  intro k hk
  exact h k ((I.toInt?_eq _ _).1 hk)

end OSR.Rubi
