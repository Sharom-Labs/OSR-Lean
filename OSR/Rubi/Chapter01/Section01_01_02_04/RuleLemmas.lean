module

public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 1.1.2.4, about the statements of its rules: where the results of rules 2 and 3 are undefined

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

theorem _root_.OSR.Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm_resultUndefinedWhereRuleApplies (I : FieldInterpretation K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm.body) ∧
    eval I (Function.update env "x" t) Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm.result := by
  let env (s:String) : K := if s="d" ∨ s="p" then (-1:K) else 1
  refine ⟨env,2,?_,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm,env,Condition.Holds,Defined,eval,toInt_neg_five,interpretation_toInt_neg_four,interpretation_toInt_neg_three,interpretation_toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some,toInt_five,toInt_six,toInt_seven]
  ·
    have v (z:K) : ContinuousAt (fun w:K => 1+-1*w^2) z := by fun_prop
    have H := (v 2).tendsto.eventually (eventually_ne_nhds (show (1+ -1*(2:K)^2)≠0 by norm_num))
    have P := (show ContinuousAt (fun w:K => 1+w^2) 2 by fun_prop).tendsto.eventually (eventually_ne_nhds (show (1+(2:K)^2)≠0 by norm_num))
    filter_upwards [H,P,eventually_ne_nhds (show (2:K)≠0 by norm_num)] with z hz hp nz
    norm_num at hz hp
    norm_num [Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm,env,Defined,eval,toInt_neg_five,interpretation_toInt_neg_four,interpretation_toInt_neg_three,interpretation_toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some,toInt_five,toInt_six,toInt_seven,hz,hp,nz]
  · norm_num [Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm,env,eval,toInt_neg_five,interpretation_toInt_neg_four,interpretation_toInt_neg_three,interpretation_toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some,toInt_five,toInt_six,toInt_seven]
  · norm_num [Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm,env,Defined,eval,toInt_neg_five,interpretation_toInt_neg_four,interpretation_toInt_neg_three,interpretation_toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some,toInt_five,toInt_six,toInt_seven]

theorem _root_.OSR.Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm_resultUndefinedWhereRuleApplies (I : FieldInterpretation K) : ∃ (env : String → K) (t:K),
    (∀ g∈Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm.body) ∧
    eval I (Function.update env "x" t) Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm.body≠0 ∧
    ¬Defined I (Function.update env "x" t) Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm.result := by
  let env (s:String) : K := if s="d" ∨ s="m" ∨ s="p" then (-1:K) else 1
  refine ⟨env,2,?_,?_,?_,?_⟩
  · norm_num [Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm,env,Condition.Holds,Defined,eval,toInt_neg_five,interpretation_toInt_neg_four,interpretation_toInt_neg_three,interpretation_toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some,toInt_five,toInt_six,toInt_seven]
  ·
    have v (z:K) : ContinuousAt (fun w:K => 1+-1*w^2) z := by fun_prop
    have H := (v 2).tendsto.eventually (eventually_ne_nhds (show (1+ -1*(2:K)^2)≠0 by norm_num))
    have P := (show ContinuousAt (fun w:K => 1+w^2) 2 by fun_prop).tendsto.eventually (eventually_ne_nhds (show (1+(2:K)^2)≠0 by norm_num))
    filter_upwards [H,P,eventually_ne_nhds (show (2:K)≠0 by norm_num)] with z hz hp nz
    norm_num at hz hp
    norm_num [Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm,env,Defined,eval,toInt_neg_five,interpretation_toInt_neg_four,interpretation_toInt_neg_three,interpretation_toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some,toInt_five,toInt_six,toInt_seven,hz,hp,nz]
  · norm_num [Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm,env,eval,toInt_neg_five,interpretation_toInt_neg_four,interpretation_toInt_neg_three,interpretation_toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some,toInt_five,toInt_six,toInt_seven]
  · norm_num [Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm,env,Defined,eval,toInt_neg_five,interpretation_toInt_neg_four,interpretation_toInt_neg_three,interpretation_toInt_neg_two,toInt_neg_one,toInt_zero,toInt_one_eq_some,toInt_two,interpretation_toInt_three,toInt_four_eq_some,toInt_five,toInt_six,toInt_seven]

end

end OSR.Toolkit
