module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.Toolkit.WeightedRecurrence
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting` in the extension, for any power reading. -/
theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.conditions rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.body
      rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.result rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "j" = j, env "n" = n, env "p" = p, env "u" = u at *
  obtain ⟨rfl, rfl⟩ := hcs
  simp only [zero_add] at *
  exact ⟨hF, fun Φ h1 => h1⟩

theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_real : rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real

theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts : rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.HoldsOffAllCuts .complex :=
  rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex

theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_complex : rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.conditions rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.body rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.conditions[0]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting,Condition.Holds,Defined,eval] at zero
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p") <;>
    project [rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting, assignmentWithUAndX, Defined, eval, hn, hp, zero] at source ⊢
  all_goals tauto

theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_real_integer_exponents : rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_complex_integer_exponents : rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_weightedRecurrenceStep _)

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.conditions rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.body rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.conditions[0]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting,Condition.Holds,Defined,eval] at zero
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p") <;>
    project [rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting, assignmentWithUAndX, Defined, eval, hn, hp, zero] at source ⊢
  all_goals tauto

theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_real_integer_exponents : rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_complex_integer_exponents : rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_weightedRecurrenceStep _)

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.conditions rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.body rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.conditions[1]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting,Condition.Holds,Defined,eval] at zero
  have twice := gs (rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.conditions[0]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting,Condition.Holds,Defined,eval] at twice
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p")  <;> cases hj : I.toInt? (2*env "n") <;>
    project [rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting, assignmentWithUAndX, Defined, eval, hn, hp, zero, twice, hj] at source ⊢
  all_goals tauto

theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule004FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.conditions rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.body rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.conditions[1]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting,Condition.Holds,Defined,eval] at zero
  have twice := gs (rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.conditions[0]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting,Condition.Holds,Defined,eval] at twice
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p")  <;> cases hj : I.toInt? (2*env "n") <;>
    project [rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting, assignmentWithUAndX, Defined, eval, hn, hp, zero, twice, hj] at source ⊢
  all_goals tauto

theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

/-- Pointwise certificate with an arbitrary value of the source weight u. -/
theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.conditions rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.body rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have zero := gs (rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.conditions[1]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting,Condition.Holds,Defined,eval] at zero
  have twice := gs (rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.conditions[0]) (by exact List.getElem_mem ..)
  project [rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting,Condition.Holds,Defined,eval] at twice
  cases hn : I.toInt? (env "n") <;> cases hp : I.toInt? (env "p")  <;> cases hj : I.toInt? (2*env "n") <;>
    project [rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting, assignmentWithUAndX, Defined, eval, hn, hp, zero, twice, hj] at source ⊢
  all_goals tauto

theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- A zero constant term drops out of the binomial. -/
theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.conditions rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.body rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.result
      rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  simp only [hcs, zero_add] at *
  exact ⟨hF, fun Φ h => h⟩

theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_real : rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_off_all_cuts : rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.HoldsOffAllCuts .complex :=
  rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex

theorem rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_complex : rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule002FunctionTimesBinomialPowerRewriting_holds_off_all_cuts

/-- A zero coefficient leaves a power of the constant term. -/
theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.conditions rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.body rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.result
      rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  simp only [hcs, zero_mul, add_zero] at *
  exact ⟨hF.2.self_of_nhds, fun Φ h => h⟩

theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_real : rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_off_all_cuts : rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.HoldsOffAllCuts .complex :=
  rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex

theorem rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_complex : rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule003FunctionTimesBinomialPowerRewriting_holds_off_all_cuts

/-- A zero middle coefficient turns the trinomial into a binomial in `x ^ (2 n)`. -/
theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.conditions rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.body rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.result
      rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  obtain ⟨hj, hb⟩ := hcs
  simp only [hj, hb, zero_mul, add_zero] at *
  exact ⟨⟨hF.1.2, hF.2⟩, fun Φ h => h⟩

theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_real : rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts : rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.HoldsOffAllCuts .complex :=
  rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex

theorem rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_complex : rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule005FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts

/-- A zero leading coefficient turns the trinomial into a binomial in `x ^ n`. -/
theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.conditions rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.body rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.result
      rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  obtain ⟨hj, hc⟩ := hcs
  simp only [hj, hc, zero_mul, add_zero] at *
  exact ⟨⟨hF.1.1, hF.2⟩, fun Φ h => h⟩

theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_real : rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts : rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.HoldsOffAllCuts .complex :=
  rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex

theorem rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_complex : rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule006FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts

end

end OSR.Rubi
