module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules001To032
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_05_02.ProofsRules002To027 -- shake: keep (proof discovery)
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: the inverse hyperbolic secant of a reciprocal -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.conditions rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.body rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.result rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting] at ht ⊢
  read_rule at ht ⊢
  have e1 : (env "c" * (env "a" + env "b" * P.pow t (env "n"))⁻¹)⁻¹ = env "a" * (env "c")⁻¹ + env "b" * P.pow t (env "n") * (env "c")⁻¹ := by
    rw [mul_inv, inv_inv]
    ring
  rw [e1] at ht
  have c0 : ¬env "c" = 0 := by
    intro h
    simp [h] at ht
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  rotate_right
  · rw [e1]
    ring
  all_goals tauto

theorem rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.heads rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.heads], fun E _ => rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting_holds_of_laws (.realWithHeads E)⟩

theorem rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.heads rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.heads], fun E _ => rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting_holds_of_laws (.complexWithHeads E)⟩

theorem rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting.heads rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting .complex := .of_off_all_cuts (by decide) rubi07_05_02Rule017FunctionTimesPowerOfArcsechOfOneOverBinomialRewriting_holds_off_all_cuts

theorem rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.conditions rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.body rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.result rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting] at ht ⊢
  read_rule at ht ⊢
  have e1 : (env "c" * (env "a" + env "b" * P.pow t (env "n"))⁻¹)⁻¹ = env "a" * (env "c")⁻¹ + env "b" * P.pow t (env "n") * (env "c")⁻¹ := by
    rw [mul_inv, inv_inv]
    ring
  rw [e1] at ht
  have c0 : ¬env "c" = 0 := by
    intro h
    simp [h] at ht
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  rotate_right
  · rw [e1]
    ring
  all_goals tauto

theorem rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.heads rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.heads], fun E _ => rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting_holds_of_laws (.realWithHeads E)⟩

theorem rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.heads rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.heads], fun E _ => rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting_holds_of_laws (.complexWithHeads E)⟩

theorem rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting.heads rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting .complex := .of_off_all_cuts (by decide) rubi07_05_02Rule018FunctionTimesPowerOfArccschOfOneOverBinomialRewriting_holds_off_all_cuts

end OSR.Rubi
