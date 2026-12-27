module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.RuleLemmas
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmProducts

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem Section03_05.weightedRecurrenceStep_power_of_log_exchange (I : FieldInterpretation K) (nonzero : ∀ x, I.lnDefined x → x≠0)
    (law : ∀ f u a (n m : ℤ), I.lnDefined f → I.lnDefined u →
      a*I.ln u=n → a*I.ln f=m → f^n=u^m) :
    WeightedRecurrenceStep I logarithmSwapRepairedRule.conditions logarithmSwapRepairedRule.body logarithmSwapRepairedRule.integrals[0].2 (.int 1) := by
  intro env guards x u src
  have guard := guards (.int (aTimesLogarithmOfVariable "f")) (by simp [logarithmSwapRepairedRule])
  simp [Condition.Holds,Defined,eval] at guard
  rcases hm : I.toInt? (env "a"*I.ln (env "f")) with _|m
  · simp [hm] at guard
  rcases hn : I.toInt? (env "a"*I.ln u) with _|n
  · simp [logarithmSwapRepairedRule,rubi03_05Rule041ExpOfLogOfFunctionRewriting,Defined,eval,assignmentWithUAndX,hn] at src
  simp [logarithmSwapRepairedRule,rubi03_05Rule041ExpOfLogOfFunctionRewriting,Defined,eval,assignmentWithUAndX,hn] at src
  have eq := law (env "f") u (env "a") n m guard.1 src.1 ((I.toInt?_eq ..).1 hn) ((I.toInt?_eq ..).1 hm)
  simpa [logarithmSwapRepairedRule,rubi03_05Rule041ExpOfLogOfFunctionRewriting,Defined,eval,assignmentWithUAndX,hm,hn,guard.1,nonzero _ src.1] using eq

theorem Section03_05.complex_zpow_eq_zpow_of_mul_log (f u a : ℂ) (n m : ℤ) (hf : f≠0) (hu : u≠0)
    (hn : a*Complex.log u=n) (hm : a*Complex.log f=m) : f^n=u^m := by
  simpa [hn,hm] using complex_cpow_mul_log_comm f u a hf hu

/-- `rubi03_05Rule041ExpOfLogOfFunctionRewritingNondegenerate`, stated through its shared definition. -/
def rubi03_05Rule041ExpOfLogOfFunctionRewritingNondegenerate : CalculusRule := { logarithmSwapRepairedRule with id := "integration.rubi03_05Rule041ExpOfLogOfFunctionRewritingNondegenerate" }

theorem rubi03_05Rule041ExpOfLogOfFunctionRewritingNondegenerate_holds_complex_integer_exponents : rubi03_05Rule041ExpOfLogOfFunctionRewritingNondegenerate.Holds .complex := by
  show logarithmSwapRepairedRule.Holds .complex
  exact rewriting_holds_of_weighted_recurrence
    (Section03_05.weightedRecurrenceStep_power_of_log_exchange .complex (fun _ h => h) Section03_05.complex_zpow_eq_zpow_of_mul_log)

theorem rubi03_05Rule041ExpOfLogOfFunctionRewritingNondegenerate_holds_real_integer_exponents : rubi03_05Rule041ExpOfLogOfFunctionRewritingNondegenerate.Holds .real := by
  show logarithmSwapRepairedRule.Holds .real
  exact rewriting_holds_of_weighted_recurrence (Section03_05.weightedRecurrenceStep_power_of_log_exchange .real (fun _ h => h.ne') (by
  intro f u a n m hf hu hn hm
  change 0<f at hf
  change 0<u at hu
  change a*Real.log u=n at hn
  change a*Real.log f=m at hm
  apply Complex.ofReal_injective
  push_cast
  apply Section03_05.complex_zpow_eq_zpow_of_mul_log (f:ℂ) (u:ℂ) (a:ℂ) n m (by exact_mod_cast hf.ne') (by exact_mod_cast hu.ne')
  · rw [← Complex.ofReal_log hu.le];exact_mod_cast hn
  · rw [← Complex.ofReal_log hf.le];exact_mod_cast hm))

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem Section03_05.log_swap_not_holds_of_half_logarithm (I : FieldInterpretation K) (F : K) (h1 : I.lnDefined 1 ∧ I.ln 1=0)
    (logF : I.ln F=1/2) : ¬ ReductionHolds I "x" rubi03_05Rule041ExpOfLogOfFunctionRewriting.conditions rubi03_05Rule041ExpOfLogOfFunctionRewriting.body rubi03_05Rule041ExpOfLogOfFunctionRewriting.result rubi03_05Rule041ExpOfLogOfFunctionRewriting.integrals := by
  intro valid
  have zero := I.toInt?_cast 0
  have base : F ≠ 1 := by
    rintro rfl
    simp [h1.2] at logF
  have dom : ∀ᶠ z in 𝓝 (0:K), Defined I (Function.update (Toolkit.sampleOnesWithGivenF F) "x" z) rubi03_05Rule041ExpOfLogOfFunctionRewriting.body := by
    filter_upwards with z
    simpa [rubi03_05Rule041ExpOfLogOfFunctionRewriting,Toolkit.sampleOnesWithGivenF,Defined,eval,h1.1,h1.2] using
      (show ∃ n : ℤ, I.toInt? (0:K)=some n ∧ (n<0 → F≠0) from ⟨0,by simpa using zero,by omega⟩)
  have res := (valid (Toolkit.sampleOnesWithGivenF F) (by simp [rubi03_05Rule041ExpOfLogOfFunctionRewriting,Toolkit.sampleOnesWithGivenF,Condition.Holds, Defined, eval,base]) 0 dom).1 ("I1",Toolkit.variableToThePowerATimesLogarithm "u" "f") (by simp [rubi03_05Rule041ExpOfLogOfFunctionRewriting])
  obtain ⟨_,n,hn⟩ := Toolkit.exponent_integer_necessary_for_log_swap I (Toolkit.sampleOnesWithGivenF F) 0 res.self_of_nhds
  have eq := (I.toInt?_eq ..).1 hn
  simp [eval,Toolkit.sampleOnesWithGivenF,logF] at eq
  have doubled : (1:K)=((2*n:ℤ):K) := by push_cast;linear_combination 2*eq
  have bad : (1:ℤ)=2*n := by exact_mod_cast doubled
  omega

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi03_05Rule041ExpOfLogOfFunctionRewriting_not_holds_real_integer_exponents : ¬ rubi03_05Rule041ExpOfLogOfFunctionRewriting.Holds .real := Section03_05.log_swap_not_holds_of_half_logarithm .real (Real.exp (1/2))
  (by norm_num [FieldInterpretation.real]) (by simp [FieldInterpretation.real])

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi03_05Rule041ExpOfLogOfFunctionRewriting_not_holds_complex_integer_exponents : ¬ rubi03_05Rule041ExpOfLogOfFunctionRewriting.Holds .complex := Section03_05.log_swap_not_holds_of_half_logarithm .complex ((Real.exp (1/2):ℝ):ℂ)
  (by norm_num [FieldInterpretation.complex]) (by
    change Complex.log ((Real.exp (1/2):ℝ):ℂ)=1/2
    rw [← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
    norm_num)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Factoring out a power of `x` uses only the integer outer order. -/
theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_of_integer_order [CharZero 𝕜] (L : InterpretationLaws I P)
    (cs : List Condition) (hp : ∀ env, AllConditionsHold I P env cs → ConditionHolds I P env (.int (.var "p"))) :
    ReductionHoldsForAllExponents I P "x" cs rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.body rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.result rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have horder := hp env hc
  simp only [rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at horder hF ⊢
  generalize env "u" = u, env "a" = a, env "m" = m, env "b" = b, env "r" = r, env "c" = c,
      env "n" = n, env "q" = q, env "p" = p at *
  obtain ⟨k1, rfl⟩ := horder
  obtain ⟨⟨H10, H11, ⟨H12, H13⟩, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) * r) (r := P.pow x r ^ k1) k1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * r) (r := P.pow x m * (P.pow x r)⁻¹) 1 (-1) 0 H10 H11
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow (I.ln (c * P.pow x n)) q * P.pow x r * b + P.pow x m
      * a ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a * P.pow x m + b * P.pow x r * P.pow (I.ln (c
      * P.pow x n)) q) (e := (k1 : 𝕜)) (r := (P.pow (I.ln (c * P.pow x n)) q * P.pow x r
      * b + P.pow x m * a) ^ k1) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (by
      rw [show a * P.pow x m + b * P.pow x r * P.pow (I.ln (c * P.pow x n)) q = (P.pow (I.ln (c
          * P.pow x n)) q * P.pow x r * b + P.pow x m * a) by ring, ])
  have hx1 : P.pow x r ≠ 0 := (L.pow_ne H11)
  have hn2 : a * (P.pow x m * (P.pow x r)⁻¹) + b * P.pow (I.ln (c * P.pow x n)) q ≠ 0 := by
    rw [show a * (P.pow x m * (P.pow x r)⁻¹) + b * P.pow (I.ln (c
        * P.pow x n)) q = ((P.pow (I.ln (c * P.pow x n)) q * P.pow x r * b + P.pow x m
        * a)) / (P.pow x r) by (generalize P.pow (I.ln (c * P.pow x n)) q = X6 at *; generalize P.pow x r = X2 at *; generalize P.pow x m = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) ((L.pow_ne H11))
  have hz1 : P.pow x r ^ (-k1) = (P.pow x r ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H11) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a * (P.pow x m * (P.pow x r)⁻¹) + b * P.pow (I.ln (c
      * P.pow x n)) q) (e := (k1 : 𝕜)) (r := (P.pow (I.ln (c * P.pow x n)) q * P.pow x r
      * b + P.pow x m * a) ^ k1 * (P.pow x r ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a * (P.pow x m * (P.pow x r)⁻¹) + b * P.pow (I.ln (c
          * P.pow x n)) q = (P.pow (I.ln (c * P.pow x n)) q * P.pow x r * b + P.pow x m * a)
          * P.pow x r ^ (-1 : ℤ) by (generalize P.pow (I.ln (c * P.pow x n)) q = X6 at *; generalize P.pow x r = X2 at *; generalize P.pow x m = X1 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x r), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp1.1, ⟨hp2.1, ⟨H12, H13⟩, H14⟩, hp4.1⟩, ?_⟩
  have hx2 : P.pow x r ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H11))
  generalize P.pow x m = X1 at *
  generalize P.pow x r = X2 at *
  generalize P.pow x n = X3 at *
  generalize X2 ^ k1 = X4 at *
  generalize I.ln (c * X3) = X5 at *
  generalize P.pow X5 q = X6 at *
  generalize (P.pow (I.ln (c * X3)) q * X2 * b + X1 * a) ^ k1 = X7 at *
  field_simp

theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.conditions rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.body rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.result rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.integrals :=
  rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_of_integer_order L _ (fun _ hc => hc.1)

theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_real : rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.HoldsForAllExponents .real := rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_off_all_cuts : rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.HoldsOffAllCuts .complex := rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_complex : rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting_holds_off_all_cuts

end

end OSR.Rubi
