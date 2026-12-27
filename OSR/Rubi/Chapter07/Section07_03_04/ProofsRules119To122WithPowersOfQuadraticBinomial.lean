module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules109To127WithPowersOfQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion_holds_real_integer_exponents : rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion.conditions rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion.body rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion.result rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion.integrals
  intro env hc t hF
  rcases hk_m : intValue? (env "m") with _ | k_m
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m] at h
  rcases hk_q : intValue? (env "q") with _ | k_q
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto)
  · exact Eventually.of_forall fun w => by simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
  · simp only [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at hb
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion.result) =
        fun w => eval FieldInterpretation.real env (.var "a") * Φ "I1" w + eval FieldInterpretation.real env (.var "b") * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansion, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
    first | ring1 | ring_nf

theorem rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.conditions rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.body rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.result rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.integrals
  intro env hc t hF
  rcases hk_m : intValue? (env "m") with _ | k_m
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m] at h
  rcases hk_q : intValue? (env "q") with _ | k_q
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at hw ⊢ <;>
      repeat' (first | assumption | linarith | (constructor; done) | constructor | tauto)
  · exact Eventually.of_forall fun w => by simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
  · simp only [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hb := hF.self_of_nhds
    simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q] at hb
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.result) =
        fun w => eval FieldInterpretation.real env (.var "a") * Φ "I1" w + eval FieldInterpretation.real env (.var "b") * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, eval, FieldInterpretation.real, Toolkit.intValue_real_zero, Toolkit.intValue_real_one, Toolkit.intValue_real_two, Toolkit.intValue_real_three, Toolkit.intValue_real_four, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_neg_two, Toolkit.intValue_real_neg_three, Toolkit.intValue_real_neg_four, hk_m, hk_q]
    first | ring1 | ring_nf

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.3.1 #127: splitting into two integrals. -/
theorem rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.conditions
      rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.body rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.result
      rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.integrals := by
  intro env _ t hF
  simp [rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbci h1 h2
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  field_simp

theorem rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01_holds_real : rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.HoldsForAllExponents .real :=
  rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting.conditions rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting.body rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting.result rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k2 : 𝕜)) (r := (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨H8, hp2.1⟩, H10⟩, hp1.1⟩, ?_⟩
  ring

theorem rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting_holds_real : rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting_holds_complex : rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule121LinearPowerTimesPowerOfLinearInArctanhOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting.conditions rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting.body rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting.result rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, hq1, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, ⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k2 : 𝕜)) (r := (f + g
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x)⁻¹
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x)⁻¹ = (a + I.fn .arctanh (variableC * x)⁻¹ * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨⟨H8, H9⟩, hp2.1⟩, H11⟩, hp1.1⟩, ?_⟩
  ring

theorem rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting_holds_real : rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting_holds_complex : rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule122LinearPowerTimesPowerOfLinearInArccothOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
