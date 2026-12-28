module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules001To016
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_05_02.ProofsRules001To016 -- shake: keep (proof discovery)
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.2: the inverse secant of a reciprocal -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.heads : List HeadSemantics := []

theorem rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.conditions rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.body rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.result rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting] at ht ⊢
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

theorem rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.heads rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.heads], fun E _ => rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting_holds_of_laws (.realWithHeads E)⟩

theorem rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.heads rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.heads], fun E _ => rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting_holds_of_laws (.complexWithHeads E)⟩

theorem rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting.heads rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting .complex := .of_off_all_cuts (by decide) rubi05_05_02Rule015FunctionTimesPowerOfArcsecOfOneOverBinomialRewriting_holds_off_all_cuts

noncomputable def rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.heads : List HeadSemantics := []

theorem rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.conditions rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.body rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.result rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting] at ht ⊢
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

theorem rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.heads rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.heads], fun E _ => rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting_holds_of_laws (.realWithHeads E)⟩

theorem rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.heads rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.heads], fun E _ => rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting_holds_of_laws (.complexWithHeads E)⟩

theorem rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting.heads rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting .complex := .of_off_all_cuts (by decide) rubi05_05_02Rule016FunctionTimesPowerOfArccscOfOneOverBinomialRewriting_holds_off_all_cuts

end

end OSR.Rubi
