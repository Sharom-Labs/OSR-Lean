module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_01.StatedRules003To008
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanLogarithm
import OSR.Toolkit.ArctanPowers
import OSR.Toolkit.CutResultSeveral
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 5.3.1: the arctangent as two logarithms, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting.heads rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_rewriting (n := "I1") (by decide) ⟨rfl, rfl, by decide⟩ (by simp [AllHeadsHaveMeaning, rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting.heads) (by simp [rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting.heads]) hE
      exact (branchCutsAreThin_arctan_monomial (fun env hc => by
        simp only [rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting] at hc
        read_rule at hc
        exact hc) fun env t ht => by
        simp only [rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting] at ht
        read_rule at ht
        exact ht.1.1).2 hi hi') fun E hE env ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting.heads) (by simp [rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_01Rule003PowerOfLinearInArctanOfXPowerRewriting] at ht hcut ⊢
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨hx, hA⟩, hP⟩ := ht
    have a0 : ∀ s : ℂ, s * env "c" * (PowerExtension.complexWithHeads E).pow (env "x") (env "n") = s * (env "c" * (PowerExtension.complexWithHeads E).pow (env "x") (env "n")) := fun s => by ring
    simp only [a0]
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    have b1 : ∀ l₁ l₂ : ℂ, env "a" + Complex.I * env "b" * l₁ * 2⁻¹ + -1 * Complex.I * env "b" * l₂ * 2⁻¹ =
        env "a" + env "b" * (Complex.I * 2⁻¹ * l₁ - Complex.I * 2⁻¹ * l₂) := fun l₁ l₂ => by ring
    simp only [b1, ← e]
    exact ⟨by tauto, trivial⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting.heads rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_rewriting (n := "I1") (by decide) ⟨rfl, rfl, by decide⟩ (by simp [AllHeadsHaveMeaning, rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting.heads) (by simp [rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting.heads]) hE
      exact (branchCutsAreThin_arccot_monomial (fun env hc => by
        simp only [rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting] at hc
        read_rule at hc
        exact hc.imp id fun h => by simpa [inv_pow] using h.2) fun env t ht => by
        simp only [rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting] at ht
        read_rule at ht
        exact ht.1.1).2 hi hi') fun E hE env ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting.heads) (by simp [rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_01Rule004PowerOfLinearInArccotOfXPowerRewriting] at ht hcut ⊢
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨⟨hx, w0⟩, hA⟩, hP⟩ := ht
    have h1 := (InterpretationLaws.complexWithHeads E).alg.mul_int (env "x") (env "n") (-1) hx
    rw [show env "n" * ((-1 : ℤ) : ℂ) = -1 * env "n" by push_cast; ring, zpow_neg_one] at h1
    have c0 : env "c" ≠ 0 := left_ne_zero_of_mul w0
    have a0 : ∀ s : ℂ, s * ((PowerExtension.complexWithHeads E).pow (env "x") (env "n"))⁻¹ * (env "c")⁻¹ = s * (env "c" * (PowerExtension.complexWithHeads E).pow (env "x") (env "n"))⁻¹ := fun s => by rw [mul_inv]; ring
    simp only [h1.2, a0]
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    have b1 : ∀ l₁ l₂ : ℂ, env "a" + Complex.I * env "b" * l₁ * 2⁻¹ + -1 * Complex.I * env "b" * l₂ * 2⁻¹ =
        env "a" + env "b" * (Complex.I * 2⁻¹ * l₁ - Complex.I * 2⁻¹ * l₂) := fun l₁ l₂ => by ring
    simp only [b1, ← e]
    exact ⟨by tauto, trivial⟩

end OSR.Rubi
