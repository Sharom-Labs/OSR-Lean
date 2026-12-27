module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRules080To096
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules001To014OfLinearPower
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter06.Section06_07_09.ProofsRules046To089ByRewriting

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: an integrated term and a new integral, and quotients of two powers -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction.conditions rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction.body rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction.result rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hab, hm, hf, hb⟩ := hc
  obtain ⟨⟨Hm, -⟩, -, h0⟩ := hF
  have hm' : m + 1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have h1 := L.shift (e := m + 1) (r := P.pow (e + f * x) m * (e + f * x)) 1 1 Hm rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have E0 := L.fn.exp_ne (c + d * x)
  rw [L.fn.sinh_exp] at h0 ⊢
  rw [L.fn.cosh_exp, show m + 1 + -1 = m by ring]
  generalize I.exp (c + d * x) = E at *
  generalize P.pow (e + f * x) m = M at *
  have h2 : (a + b * E) ^ 2 = 2 * b * E * (a + b * ((E - E⁻¹) * 2⁻¹)) := by
    field_simp
    linear_combination hab
  have h3 : a + b * E ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at h2
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) E0) h0 h2.symm
  have h4 : (a + b * ((E - E⁻¹) * 2⁻¹))⁻¹ = 2 * b * E * ((a + b * E) ^ 2)⁻¹ := by
    rw [h2]
    field_simp
  refine ⟨⟨Hm, h3⟩, ⟨h1.1, mul_ne_zero (mul_ne_zero hb hf) hm'⟩, ?_⟩
  rw [h4]
  field_simp
  linear_combination -M * hab

theorem rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction_holds_complex : rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule003LinearPowerTimesCoshOverLinearInSinhReduction_holds_of_laws .complex

theorem rubi06_07_09Rule090TwoTanhsReduction_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule090TwoTanhsReduction.conditions rubi06_07_09Rule090TwoTanhsReduction.body rubi06_07_09Rule090TwoTanhsReduction.result rubi06_07_09Rule090TwoTanhsReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_09Rule090TwoTanhsReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule090TwoTanhsReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hbd, hd⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have n1 := L.fn.tanh_ne _ h1
  have n2 := L.fn.tanh_ne _ h2
  have hs : d = b ∨ d = -b := by
    have : (d - b) * (d + b) = 0 := by linear_combination -hbd
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by linear_combination h)
    · exact .inr (by linear_combination h)
  refine ⟨⟨L.fn.sech_of _ n1, L.fn.sech_of _ n2⟩, by simp [hd, L.cosh_defined], ?_⟩
  simp only [L.fn.csch_eq, L.fn.sech_eq, L.fn.tanh_eq, L.fn.coth_eq]
  rcases hs with rfl | rfl
  · rw [Section06_07_09.cosh_difference L (u := c + d * x) (v := a + d * x) (w := (d * c + -1 * a * d) * d⁻¹) (by field_simp; ring)]
    field_simp
    ring
  · have b0 : b ≠ 0 := fun h => hd (by rw [h, neg_zero])
    rw [Section06_07_09.cosh_difference L (u := -(c + -b * x)) (v := a + b * x) (w := (b * c + -1 * a * -b) * (-b)⁻¹) (by field_simp; ring),
      (Section06_07_09.hyperbolic_neg L (c + -b * x)).1, (Section06_07_09.hyperbolic_neg L (c + -b * x)).2]
    generalize I.fn .sinh (a + b * x) = SA at *
    generalize I.fn .cosh (a + b * x) = CA at *
    generalize I.fn .sinh (c + -b * x) = SC at *
    generalize I.fn .cosh (c + -b * x) = CC at *
    field_simp
    ring

theorem rubi06_07_09Rule090TwoTanhsReduction_holds_real : rubi06_07_09Rule090TwoTanhsReduction.HoldsForAllExponents .real := rubi06_07_09Rule090TwoTanhsReduction_holds_of_laws .real

theorem rubi06_07_09Rule090TwoTanhsReduction_holds_complex : rubi06_07_09Rule090TwoTanhsReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule090TwoTanhsReduction_holds_of_laws .complex

theorem rubi06_07_09Rule091TwoCothsReduction_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule091TwoCothsReduction.conditions rubi06_07_09Rule091TwoCothsReduction.body rubi06_07_09Rule091TwoCothsReduction.result rubi06_07_09Rule091TwoCothsReduction.integrals := by
  refine L.reduction_holds (derivative% rubi06_07_09Rule091TwoCothsReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_09Rule091TwoCothsReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, ite_false, ite_true, Bool.false_and,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hbd, hd⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have n1 := L.fn.coth_ne _ h1
  have n2 := L.fn.coth_ne _ h2
  have hs : d = b ∨ d = -b := by
    have : (d - b) * (d + b) = 0 := by linear_combination -hbd
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by linear_combination h)
    · exact .inr (by linear_combination h)
  refine ⟨⟨L.fn.csch_of _ n1, L.fn.csch_of _ n2⟩, by simp [hd, L.cosh_defined], ?_⟩
  simp only [L.fn.csch_eq, L.fn.sech_eq, L.fn.tanh_eq, L.fn.coth_eq]
  rcases hs with rfl | rfl
  · rw [Section06_07_09.cosh_difference L (u := c + d * x) (v := a + d * x) (w := (d * c + -1 * a * d) * d⁻¹) (by field_simp; ring)]
    field_simp
    ring
  · have b0 : b ≠ 0 := fun h => hd (by rw [h, neg_zero])
    rw [Section06_07_09.cosh_difference L (u := -(c + -b * x)) (v := a + b * x) (w := (b * c + -1 * a * -b) * (-b)⁻¹) (by field_simp; ring),
      (Section06_07_09.hyperbolic_neg L (c + -b * x)).1, (Section06_07_09.hyperbolic_neg L (c + -b * x)).2]
    generalize I.fn .sinh (a + b * x) = SA at *
    generalize I.fn .cosh (a + b * x) = CA at *
    generalize I.fn .sinh (c + -b * x) = SC at *
    generalize I.fn .cosh (c + -b * x) = CC at *
    field_simp
    ring

theorem rubi06_07_09Rule091TwoCothsReduction_holds_real : rubi06_07_09Rule091TwoCothsReduction.HoldsForAllExponents .real := rubi06_07_09Rule091TwoCothsReduction_holds_of_laws .real

theorem rubi06_07_09Rule091TwoCothsReduction_holds_complex : rubi06_07_09Rule091TwoCothsReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_09Rule091TwoCothsReduction_holds_of_laws .complex

theorem rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting.conditions rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting.body rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting.result rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [ruleSechPowerOverPowerOfCombination, ruleCschPowerOverPowerOfCombination, derivedRuleFromRubiFile, rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "v" = v, env "m" = m, env "n" = n at *
  obtain ⟨⟨k, rfl⟩, hn⟩ := hc
  obtain rfl : n = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination hn
  obtain ⟨⟨h1, -⟩, -, h2⟩ := hF
  have n1 := L.fn.sech_ne _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have e1 : a * I.fn .cosh v + b * I.fn .sinh v = I.fn .cosh v * (a + b * I.fn .tanh v) := by
    rw [L.fn.tanh_eq]
    field_simp
  rw [e1]
  refine ⟨⟨⟨L.cosh_defined _, L.sinh_defined _⟩, L.pow.int_defined _ _ (mul_ne_zero n1 n2)⟩, ?_⟩
  simp only [L.pow.pow_int]
  rw [L.fn.sech_eq, mul_zpow, inv_zpow, zpow_neg]

theorem rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting_holds_real : rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting.HoldsForAllExponents .real := rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting_holds_of_laws .real

theorem rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting_holds_off_all_cuts : rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting.HoldsOffAllCuts .complex := rubi06_07_09Rule084PowerOfSechOfFunctionTimesPowerOfLinearInTanhOfFunctionRewriting_holds_of_laws .complex

theorem rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting.conditions rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting.body rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting.result rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [ruleSechPowerOverPowerOfCombination, ruleCschPowerOverPowerOfCombination, derivedRuleFromRubiFile, rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, Bool.false_and, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "v" = v, env "m" = m, env "n" = n at *
  obtain ⟨⟨k, rfl⟩, hn⟩ := hc
  obtain rfl : n = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination hn
  obtain ⟨⟨h1, -⟩, -, h2⟩ := hF
  have n1 := L.fn.csch_ne _ h1
  have n2 := L.pow.ne_zero _ _ h2
  have e1 : b * I.fn .cosh v + a * I.fn .sinh v = I.fn .sinh v * (a + b * I.fn .coth v) := by
    rw [L.fn.coth_eq]
    field_simp
    ring
  rw [e1]
  refine ⟨⟨⟨L.cosh_defined _, L.sinh_defined _⟩, L.pow.int_defined _ _ (mul_ne_zero n1 n2)⟩, ?_⟩
  simp only [L.pow.pow_int]
  rw [L.fn.csch_eq, mul_zpow, inv_zpow, zpow_neg]

theorem rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting_holds_real : rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting.HoldsForAllExponents .real := rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting_holds_of_laws .real

theorem rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting_holds_off_all_cuts : rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting.HoldsOffAllCuts .complex := rubi06_07_09Rule085PowerOfCschOfFunctionTimesPowerOfLinearInCothOfFunctionRewriting_holds_of_laws .complex

end

end OSR.Rubi
