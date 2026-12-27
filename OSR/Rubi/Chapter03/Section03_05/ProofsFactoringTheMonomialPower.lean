module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_05.ProofsRules041To045ByRewriting

@[expose] public noncomputable section

/-! # Factoring the monomial out of a power of a sum

An integer outer order permits factoring regardless of the sign of the
monomial factor. The written powers themselves enforce local definedness;
there is no need for the nonzero tests on the parameters.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the integer outer order but drop the nonzero selectors. -/
def rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingIntegerOuterOrder : CalculusRule :=
  { rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting with
    id := "integration.rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingIntegerOuterOrder"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:45"
    description := "Factor a monomial power out of a powered sum with integer outer order"
    conditions := [.int (.var "p")] }

theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingIntegerOuterOrder_holds_real :
    rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingIntegerOuterOrder.HoldsForAllExponents .real :=
  rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_of_integer_order InterpretationLaws.real _ (fun _ hc => hc.1)

theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingIntegerOuterOrder_holds_complex :
    rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingIntegerOuterOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_of_integer_order InterpretationLaws.complex _ (fun _ hc => hc.1)

def factoringSample (s : String) : ℝ :=
  if s = "p" ∨ s = "b" ∨ s = "n" ∨ s = "q" then 0 else if s = "c" then Real.exp 1 else 1

/-- An instance with zero order and vanishing logarithmic coefficient. -/
theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingIntegerOuterOrder_instance :
    (∀ c ∈ rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingIntegerOuterOrder.conditions,
      ConditionHoldsWithPowers .real .real factoringSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update factoringSample "x" x) rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingIntegerOuterOrder.body := by
  constructor
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    norm_num [factoringSample, ConditionHoldsWithPowers, evalWithPowers, FieldInterpretation.real,
      intValue?_eq_some_iff, DefinedWithPowers]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    change 0 < x at hx
    norm_num [rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingIntegerOuterOrder, rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting, factoringSample,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
      Real.rpow_intCast, Real.rpow_zero, Real.rpow_one, Real.log_exp, Real.exp_pos, hx]

def signSample (s : String) : ℝ :=
  if s = "p" then 1 / 2 else if s = "b" then -2 else if s = "n" ∨ s = "q" then 0
  else if s = "c" then Real.exp 1 else 1

/-- With no outer-order guard, each negative `x` gives a positive source base
    `-x`, but the residual requires `x^(1/2)` and has no real value. -/
theorem factored_monomial_half_order_has_no_real_value :
    (∀ᶠ x : ℝ in 𝓝 (-1), DefinedWithPowers .real .real
      (Function.update signSample "x" x) rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.body) ∧
    ¬ DefinedWithPowers .real .real (Function.update signSample "x" (-1))
      (rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.integrals.head!).2 := by
  constructor
  · filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    change x < 0 at hx
    norm_num [rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting, signSample, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, Real.rpow_zero, Real.rpow_one, Real.log_exp,
      Real.exp_pos, intValue?_eq_some_iff, DefinedWithPowers]
    exact ⟨⟨Or.inr ⟨ne_of_lt hx, 1, by norm_num⟩, Or.inr ⟨ne_of_lt hx, 0, by norm_num⟩⟩,
      Or.inl (by linarith)⟩
  · norm_num [rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting, signSample, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, DefinedWithPowers]
    intro k hk
    have hk' : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact (show (2 * k : ℤ) ≠ 1 by omega) (by exact_mod_cast hk') |>.elim

end OSR.Rubi
