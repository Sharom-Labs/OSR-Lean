module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules001To076
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealRule
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rubi section 4.1.7: cosine squares without order-selection tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Noninteger real powers of cosine already require a positive base; only odd integers lose their sign on squaring. -/
def rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithRealSquarePower : CalculusRule := { rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting with
  id := "integration.rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithRealSquarePower"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:24"
  conditions := [.or (.nint (.var "m")) (.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))))] }

theorem rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithRealSquarePower_holds_real : rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithRealSquarePower.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithRealSquarePower, rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨h1, h2, h3⟩ := hF
  have c0 := L.pow.ne_zero _ _ h1
  have q : 1 + -1 * Real.sin (e + f * x) ^ 2 = Real.cos (e + f * x) ^ 2 :=
    by linear_combination -Real.sin_sq_add_cos_sq (e + f * x)
  change (¬∃ M : ℤ, m = M) ∨ (∃ M : ℤ, m * 2⁻¹ = M) at hc
  rcases hc with hm | ⟨M, hM⟩
  · have hc' : 0 < Real.cos (e + f * x) := RealRule.pos_of_not_int hm h1
    simp only [FieldInterpretation.real] at h1 h2 h3 ⊢
    rw [q]
    refine ⟨⟨.inl (sq_pos_of_pos hc'), h2, h3⟩, ?_⟩
    simp only [PowerExtension.real]
    rw [← Real.rpow_two (Real.cos (e + f * x)), ← Real.rpow_mul hc'.le,
      show (2 : ℝ) * (m * 2⁻¹) = m by ring]

  · obtain rfl : m = ((2 * M : ℤ) : ℝ) := by push_cast; linear_combination 2 * hM
    have hM' : ((2 * M : ℤ) : ℝ) * 2⁻¹ = (M : ℝ) := hM
    simp only [FieldInterpretation.real] at h2 h3 ⊢
    rw [q, hM', L.pow.pow_int, L.pow.pow_int]
    refine ⟨⟨L.pow.int_defined _ M (pow_ne_zero 2 c0), h2, h3⟩, ?_⟩
    rw [zpow_mul]
    norm_cast


theorem rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithRealSquarePower_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" then 1/2 else 1
    (∀ c ∈ rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithRealSquarePower.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithRealSquarePower.body := by
  have h : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  norm_num [rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithRealSquarePower, rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, h, hc]

  refine Or.inl (fun j hj => ?_)
  have hJ : (2 * j : ℤ) = 1 := by exact_mod_cast (show (2:ℝ) * j = 1 by linarith)
  omega

/-- An even integer order can be halved after squaring. The untouched binomial power needs no parity test. -/
def rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder : CalculusRule := { rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting with
  id := "integration.rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:24"
  conditions := [.int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))] }

theorem rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder.conditions rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder.body rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder.result rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder, rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, zero_div, add_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨M, hM⟩ := hc
  obtain rfl : m = ((2 * M : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hM
  obtain ⟨h1, h2, h3⟩ := hF
  have c0 := L.pow.ne_zero _ _ h1
  have q : 1 + -1 * I.sin (e + f * x) ^ 2 = I.cos (e + f * x) ^ 2 := by linear_combination -L.fn.sq (e + f * x)
  have hM' : ((2 * M : ℤ) : 𝕜) * 2⁻¹ = (M : 𝕜) := hM
  rw [q, hM', L.pow.pow_int, L.pow.pow_int]
  refine ⟨⟨L.pow.int_defined _ M (pow_ne_zero 2 c0), h2, h3⟩, ?_⟩
  rw [zpow_mul]
  norm_cast


theorem rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder_holds_complex : rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then 0 else if s = "m" then 0 else 1
    (∀ c ∈ rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder.body := by
  have h : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have hs' : Complex.sin 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_mem_slitPlane]; exact h
  have hc' : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  norm_num [rubi04_01_07Rule060CosPowerOverBinomialInSinRewritingWithEvenCosineOrder, rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, hs', hc', Complex.slitPlane_ne_zero hs', Complex.slitPlane_ne_zero hc']

end OSR.Rubi
