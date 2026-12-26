module

public import OSR.Rubi.Chapter03.Section03_02_03.RuleLemmas
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- The extra p=0 branch admits d=0 and a nonzero integrand on the whole line. -/
theorem Section03_02_03.rule001_applies_with_d_eq_zero (I : FieldInterpretation K) (logone : I.lnDefined 1) :
    ∃ (env : String → K) (t : K), (∀ g∈rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.conditions,g.Holds I env) ∧
      env "d"=0 ∧ (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.body) ∧
      eval I (Function.update env "x" t) rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.body≠0 := by
  have one : I.toInt? (1:K)=some 1 := (I.toInt?_eq _ _).2 (by simp)
  have zero : I.toInt? (0:K)=some 0 := (I.toInt?_eq _ _).2 (by simp)
  refine ⟨Toolkit.sampleWithBDSZeroAndGivenP 0,0,?_,by simp [Toolkit.sampleWithBDSZeroAndGivenP],?_,?_⟩
  · simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy,rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting,Condition.Holds,Defined,eval,Toolkit.sampleWithBDSZeroAndGivenP,zero]
  · filter_upwards with z
    simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy,
      rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting, Defined, eval,
      Toolkit.linearCPlusDTimesX, Toolkit.sampleWithBDSZeroAndGivenP, one, zero, logone]
  · simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy,rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting,eval,Toolkit.sampleWithBDSZeroAndGivenP,zero]

end

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

/-- The wildcard u accepts an arbitrary pointwise weight. -/
theorem Section03_02_03.proportional_logarithm_weighted_step (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.conditions rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.body rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.integrals[0].2 (.int 1) := by
  intro env guards z weight source
  let E := assignmentWithUAndX env z weight
  have base : Defined I E fTimesProductOfLinearPowersPAndQ := source.2.1.1.2.1
  obtain ⟨dom,eq⟩ := linear_powers_product_eq_proportional_linear_power I env z weight guards base
  change Defined I E (uTimesPowerOfLogarithmOfETimesPower fTimesProductOfLinearPowersPAndQ) at source
  change True ∧ Defined I E (uTimesPowerOfLogarithmOfETimesPower fTimesProportionalLinearPowerPPlusQ) ∧ eval I E (uTimesPowerOfLogarithmOfETimesPower fTimesProductOfLinearPowersPAndQ)=eval I env (.int 1)*eval I E (uTimesPowerOfLogarithmOfETimesPower fTimesProportionalLinearPowerPPlusQ)
  have wrap (a : Expr) : Defined I E (uTimesPowerOfLogarithmOfETimesPower a) ↔ Defined I E a ∧
      (∃ j, I.toInt? (E "r")=some j ∧ (j<0 → eval I E a≠0)) ∧
      I.lnDefined (E "e"*eval I E (.pow a (variableExpression "r"))) ∧
      ∃ j, I.toInt? (E "s")=some j ∧ (j<0 → I.ln (E "e"*eval I E (.pow a (variableExpression "r")))≠0) := by
    simp [Defined,eval,and_assoc]
  have valpow : eval I E (powerExpression fTimesProductOfLinearPowersPAndQ (variableExpression "r")) = eval I E (powerExpression fTimesProportionalLinearPowerPPlusQ (variableExpression "r")) := by
    change (match I.toInt? (E "r") with | some n => eval I E fTimesProductOfLinearPowersPAndQ^n | none => 0) = _
    rw [show eval I E fTimesProductOfLinearPowersPAndQ = eval I E fTimesProportionalLinearPowerPPlusQ from eq]
    rfl
  refine ⟨trivial,(wrap _).2 ?_,?_⟩
  · have facts := (wrap _).1 source
    rw [← valpow, ← show eval I E fTimesProductOfLinearPowersPAndQ=eval I E fTimesProportionalLinearPowerPPlusQ from eq]
    exact ⟨dom,facts.2⟩
  · have ext (a b : Expr) (h : eval I E a = eval I E b) :
        eval I E (uTimesPowerOfLogarithmOfETimesPower a)=eval I E (uTimesPowerOfLogarithmOfETimesPower b) := by
      simp only [eval,h]
    simpa [eval] using ext fTimesProductOfLinearPowersPAndQ fTimesProportionalLinearPowerPPlusQ eq

/-- `rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate`, stated through its shared definition. -/
def rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate : CalculusRule := { rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy with id := "integration.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate" }

theorem rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate_holds_real_integer_exponents : rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate.Holds .real := by
  show rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.Holds .real
  exact rewriting_holds_of_weighted_recurrence (Section03_02_03.proportional_logarithm_weighted_step _)

theorem rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate_holds_complex_integer_exponents : rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate.Holds .complex := by
  show rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.Holds .complex
  exact rewriting_holds_of_weighted_recurrence (Section03_02_03.proportional_logarithm_weighted_step _)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_complex_integer_exponents : rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate) rfl [(.or (.ne (.var "d") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting, rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate, rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting_holds_real_integer_exponents : rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate) rfl [(.or (.ne (.var "d") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting, rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate, rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerate_holds_real_integer_exponents
