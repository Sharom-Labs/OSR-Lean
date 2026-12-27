module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_05.StatedRules013To016
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanLogarithm
import OSR.Toolkit.ArctanPowers
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 5.3.5: the arctangent as two logarithms, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion.heads rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion.heads]) (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion.heads) (by simp [rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion.heads]) hE
      refine (branchCutsAreThin_arctan_of_varying_or_constant_argument fun env hc => ?_).2 hi hi'
      by_cases b0 : env "b" = 0
      · refine .inr fun t ht => ?_
        simp only [rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion] at hc ht
        read_rule at hc ht ⊢
        have h2 := hc.resolve_left (not_not.2 b0)
        rw [b0]
        simp only [zero_mul, add_zero]
        exact h2
      · refine .inl ⟨[.ne (.var "b") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, b0], fun env hc t ht => ?_⟩
        simp only [rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion] at ht
        read_rule at hc ht ⊢
        have h1 := ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
        exact ⟨_, h1, by simpa using hc⟩) fun E hi hi' env ht hcut => by
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_05Rule013ArctanOfLinearOverBinomialExpansion] at ht hcut ⊢
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hA, x0⟩ := ht
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    have a1 : ∀ s : ℂ, 1 + -1 * s * env "a" + -1 * s * env "b" * env "x" = 1 + -1 * s * (env "a" + env "b" * env "x") := fun s => by ring
    have a2 : ∀ s : ℂ, 1 + s * env "a" + s * env "b" * env "x" = 1 + s * (env "a" + env "b" * env "x") := fun s => by ring
    simp only [a1, a2]
    exact ⟨by tauto, by tauto, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion.heads rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion.heads]) (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion.heads) (by simp [rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion.heads]) hE
      refine (branchCutsAreThin_arctan_of_varying_or_constant_argument fun env hc => ?_).2 hi hi'
      by_cases b0 : env "b" = 0
      · refine .inr fun t ht => ?_
        simp only [rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion] at hc ht
        read_rule at hc ht ⊢
        have w0 := ht.1.1
        have h2 := hc.resolve_left (not_not.2 b0)
        rw [b0] at w0 ⊢
        simp only [zero_mul, add_zero] at w0 ⊢
        exact ⟨w0, by simpa [inv_pow] using h2.2⟩
      · refine .inl ⟨[.ne (.var "b") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, b0], fun env hc t ht => ?_⟩
        simp only [rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion] at ht
        read_rule at hc ht ⊢
        have w0 := ht.1.1
        have h1 := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).fun_inv w0
        exact ⟨_, w0, h1, div_ne_zero (by simpa using hc) (pow_ne_zero _ w0)⟩) fun E hi hi' env ht hcut => by
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_05Rule014ArccotOfLinearOverBinomialExpansion] at ht hcut ⊢
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨w0, hA⟩, x0⟩ := ht
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    have a1 : ∀ s : ℂ, (-1 * s + env "a" + env "b" * env "x") * (env "a" + env "b" * env "x")⁻¹ = 1 + -1 * s * (env "a" + env "b" * env "x")⁻¹ := fun s => by
      field_simp
      ring
    have a2 : ∀ s : ℂ, (s + env "a" + env "b" * env "x") * (env "a" + env "b" * env "x")⁻¹ = 1 + s * (env "a" + env "b" * env "x")⁻¹ := fun s => by
      field_simp
      ring
    simp only [a1, a2]
    exact ⟨by tauto, by tauto, by rw [e]; ring⟩

end OSR.Rubi
