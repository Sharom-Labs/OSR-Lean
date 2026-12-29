module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules001To022
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanLogarithm
import OSR.Toolkit.ArctanPowers
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.CutResultSeveral
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 5.3.2: the arctangent as two logarithms, over ℂ
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cut of `ln x` and the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rubi05_03_02Rule001LinearInArctanOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule001LinearInArctanOverXReduction.heads rubi05_03_02Rule001LinearInArctanOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule001LinearInArctanOverXReduction.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_02Rule001LinearInArctanOverXReduction.heads) (by simp [rubi05_03_02Rule001LinearInArctanOverXReduction.heads]) hE
      refine branchCutsAreThin_cons_of_deriv ((branchCutsAreThin_arctan_of_varying_or_constant_argument fun env _ => ?_).2 hi hi') ?_
      · by_cases c0 : env "c" = 0
        · refine .inr fun t _ => ?_
          read_rule
          simp only [c0, zero_mul]
          exact ⟨by simp, by simp, by simp⟩
        refine .inl ⟨[.ne (.var "c") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, c0], fun env hc t ht => ?_⟩
        simp only [rubi05_03_02Rule001LinearInArctanOverXReduction] at ht
        read_rule at hc ht ⊢
        have h1 := (hasDerivAt_id' t).const_mul (env "c")
        exact ⟨_, h1, by simpa using hc⟩
      · refine fun env _ t _ => ⟨fun _ => 1, .of_forall fun v => ?_⟩
        read_rule
        exact ⟨hasDerivAt_id' v, one_ne_zero⟩) fun E hE env _ t ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_02Rule001LinearInArctanOverXReduction.heads) (by simp [rubi05_03_02Rule001LinearInArctanOverXReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_02Rule001LinearInArctanOverXReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at ht hcut
    simp only [SeveralIntegralsReductionAt, rubi05_03_02Rule001LinearInArctanOverXReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hA, x0⟩ := ht
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut.2
    have a1 : ∀ s : ℂ, s * env "c" * t = s * (env "c" * t) := fun s => by ring
    simp only [a1]
    refine ⟨fun v => env "a" * Complex.log v, fun n => if n = "I1" then Complex.I * env "b" * 2⁻¹ else -1 * Complex.I * env "b" * 2⁻¹, _,
      fun v z => ?_, (Complex.hasStrictDerivAt_log hcut.1).hasDerivAt.const_mul _, ?_, ?_, ?_⟩
    · simp
      ring_nf
      rfl
    · tauto
    · tauto
    · simp only [e]
      simp
      ring

/-- Off the branch cut of `ln x` and the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rubi05_03_02Rule002LinearInArccotOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule002LinearInArccotOverXReduction.heads rubi05_03_02Rule002LinearInArccotOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule002LinearInArccotOverXReduction.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_02Rule002LinearInArccotOverXReduction.heads) (by simp [rubi05_03_02Rule002LinearInArccotOverXReduction.heads]) hE
      refine branchCutsAreThin_cons_of_deriv ((branchCutsAreThin_arctan_of_varying_or_constant_argument fun env _ => .inl ⟨[], by simp, fun env _ t ht => ?_⟩).2 hi hi') ?_
      · simp only [rubi05_03_02Rule002LinearInArccotOverXReduction] at ht
        read_rule at ht ⊢
        have w0 := ht.1.1
        have h1 := (((hasDerivAt_id' t).const_mul (env "c")).fun_inv w0)
        exact ⟨_, w0, h1, div_ne_zero (by simpa using left_ne_zero_of_mul w0) (pow_ne_zero _ w0)⟩
      · refine fun env _ t _ => ⟨fun _ => 1, .of_forall fun v => ?_⟩
        read_rule
        exact ⟨hasDerivAt_id' v, one_ne_zero⟩) fun E hE env _ t ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_02Rule002LinearInArccotOverXReduction.heads) (by simp [rubi05_03_02Rule002LinearInArccotOverXReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_02Rule002LinearInArccotOverXReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at ht hcut
    simp only [SeveralIntegralsReductionAt, rubi05_03_02Rule002LinearInArccotOverXReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨w0, hA⟩, x0⟩ := ht
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut.2
    refine ⟨fun v => env "a" * Complex.log v, fun n => if n = "I1" then Complex.I * env "b" * 2⁻¹ else -1 * Complex.I * env "b" * 2⁻¹, _,
      fun v z => ?_, (Complex.hasStrictDerivAt_log hcut.1).hasDerivAt.const_mul _, ?_, ?_, ?_⟩
    · simp
      ring_nf
      rfl
    · have c0 := left_ne_zero_of_mul w0; tauto
    · tauto
    · simp only [e]
      simp
      ring


/-- Reflect the elementary logarithm to use the complementary side of its cut. -/
def rubi05_03_02Rule002LinearInArccotOverXReductionWithReflectedLogarithm : CalculusRule :=
  { rubi05_03_02Rule002LinearInArccotOverXReduction with
    id := "integration.rubi05_03_02Rule002LinearInArccotOverXReductionWithReflectedLogarithm"
    result := (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app1 .ln (.app1 .neg (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "b")) (.pow (.int 2) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.pow (.int 2) (.int (-1)))) (.var "I2")))
    offCutComplex := [(.app1 .neg (.var "x")), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))] }

noncomputable def rubi05_03_02Rule002LinearInArccotOverXReductionWithReflectedLogarithm.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi05_03_02Rule002LinearInArccotOverXReductionWithReflectedLogarithm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule002LinearInArccotOverXReductionWithReflectedLogarithm.heads rubi05_03_02Rule002LinearInArccotOverXReductionWithReflectedLogarithm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule002LinearInArccotOverXReductionWithReflectedLogarithm.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_02Rule002LinearInArccotOverXReductionWithReflectedLogarithm.heads) (by simp [rubi05_03_02Rule002LinearInArccotOverXReductionWithReflectedLogarithm.heads]) hE
      refine branchCutsAreThin_cons_of_deriv ((branchCutsAreThin_arctan_of_varying_or_constant_argument fun env _ => .inl ⟨[], by simp, fun env _ t ht => ?_⟩).2 hi hi') ?_
      · simp only [rubi05_03_02Rule002LinearInArccotOverXReductionWithReflectedLogarithm, rubi05_03_02Rule002LinearInArccotOverXReduction] at ht
        read_rule at ht ⊢
        have w0 := ht.1.1
        have h1 := (((hasDerivAt_id' t).const_mul (env "c")).fun_inv w0)
        exact ⟨_, w0, h1, div_ne_zero (by simpa using left_ne_zero_of_mul w0) (pow_ne_zero _ w0)⟩
      · refine fun env _ t _ => ⟨fun _ => -1, .of_forall fun v => ?_⟩
        read_rule
        exact ⟨(hasDerivAt_id' v).neg, neg_ne_zero.mpr one_ne_zero⟩) fun E hE env _ t ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_02Rule002LinearInArccotOverXReductionWithReflectedLogarithm.heads) (by simp [rubi05_03_02Rule002LinearInArccotOverXReductionWithReflectedLogarithm.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_02Rule002LinearInArccotOverXReductionWithReflectedLogarithm, rubi05_03_02Rule002LinearInArccotOverXReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at ht hcut
    simp only [SeveralIntegralsReductionAt, rubi05_03_02Rule002LinearInArccotOverXReductionWithReflectedLogarithm, rubi05_03_02Rule002LinearInArccotOverXReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨w0, hA⟩, x0⟩ := ht
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut.2
    refine ⟨fun v => env "a" * Complex.log (-v), fun n => if n = "I1" then Complex.I * env "b" * 2⁻¹ else -1 * Complex.I * env "b" * 2⁻¹, env "a" * t⁻¹,
      fun v z => ?_, (((Complex.hasStrictDerivAt_log hcut.1).hasDerivAt.comp t (hasDerivAt_id' t).neg).const_mul _).congr_deriv (by simp [mul_comm]), ?_, ?_, ?_⟩
    · simp
      ring_nf
      rfl
    · have c0 := left_ne_zero_of_mul w0; tauto
    · exact ⟨⟨neg_ne_zero.mpr x0, hi'⟩, hi'⟩
    · simp only [e]
      simp
      ring

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.heads rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_rewriting (n := "I1") (by decide) ⟨rfl, rfl, by decide⟩ (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.heads) (by simp [rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.heads]) hE
      exact (branchCutsAreThin_arctan_monomial (fun env hc => by
        simp only [rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting] at hc
        read_rule at hc
        exact hc) fun env t ht => by
        simp only [rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting] at ht
        read_rule at ht
        exact ht.2.1.1).2 hi hi') fun E hE env ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.heads) (by simp [rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_02Rule011XPowerTimesPowerOfLinearInArctanOfXPowerRewriting] at ht hcut ⊢
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hm, ⟨hx, hA⟩, hP⟩ := ht
    have a0 : ∀ s : ℂ, s * env "c" * (PowerExtension.complexWithHeads E).pow (env "x") (env "n") = s * (env "c" * (PowerExtension.complexWithHeads E).pow (env "x") (env "n")) := fun s => by ring
    simp only [a0]
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    have b1 : ∀ l₁ l₂ : ℂ, env "a" + Complex.I * env "b" * l₁ * 2⁻¹ + -1 * Complex.I * env "b" * l₂ * 2⁻¹ =
        env "a" + env "b" * (Complex.I * 2⁻¹ * l₁ - Complex.I * 2⁻¹ * l₂) := fun l₁ l₂ => by ring
    simp only [b1, ← e]
    exact ⟨by tauto, trivial⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value. -/
theorem rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_rewriting (n := "I1") (by decide) ⟨rfl, rfl, by decide⟩ (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads) (by simp [rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads]) hE
      exact (branchCutsAreThin_arccot_monomial (fun env hc => by
        simp only [rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting] at hc
        read_rule at hc
        exact hc.imp id fun h => by simpa [inv_pow] using h.2) fun env t ht => by
        simp only [rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting] at ht
        read_rule at ht
        exact ht.2.1.1).2 hi hi') fun E hE env ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads) (by simp [rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_02Rule012XPowerTimesPowerOfLinearInArccotOfXPowerRewriting] at ht hcut ⊢
    read_rule at ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hm, ⟨⟨hx, w0⟩, hA⟩, hP⟩ := ht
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
