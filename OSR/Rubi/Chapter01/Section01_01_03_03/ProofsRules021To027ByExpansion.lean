module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.Lemmas.Provenance
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy with NeQ[d, 0]; NeQ[p, 0] -/
def rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))), ("I2", .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "p", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 1)) (.int 0), .int (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9141
  description := "rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy with NeQ[d, 0]; NeQ[p, 0]"
  provenance := Section01_01_03_03.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:18" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m#18"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) [CharZero 𝕜] :
    ReductionHolds I "x" rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.conditions rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.body rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.result rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN3 := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN3
  have hN4 := hc (.ne (.var "p") (.int 0)) (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN4
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, Defined, eval, hk_n, hk_p] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have e_n1 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have e_p1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at heq
  have hk2 : k = 2 := by
    have hz : ((j * (k - 1) + 1 : ℤ) : 𝕜) = 0 := by push_cast; rw [← h_n, ← h_p]; linear_combination heq
    have hz' : j * (k - 1) = -1 := by have := (Int.cast_eq_zero.mp hz); omega
    have hp0 : k ≠ 0 := by
      intro h0; apply hN4; rw [h_p, h0]; simp
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' hz' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have em1 : I.toInt? (env "p" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have em1' : I.toInt? (env "p" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hk1 : ¬ (k - 1 < 0) := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1, em1, em1', hk1] at hw ⊢ <;> first | exact hw | exact hw.1.1 | exact ⟨hw.2.1, hw.2.2⟩ | exact ⟨hw.1.1, hw.2.1, hw.2.2⟩ | (simp [em1, em1', hk1] at hw ⊢; tauto) | (simp [em1, em1', hk1]; tauto)
  · filter_upwards [hF] with w hw
    simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1, hN0, hN3, hN4] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto
  · simp only [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1] at hw
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.result) =
        fun w => (((env "b" * (env "d")⁻¹) * Φ "I1" w) + ((((-1) * ((env "b" * env "c") + (((-1) * env "a") * env "d"))) * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, eval, hk_n, hk_p, em1, em1', Toolkit.toInt_neg_one]
    rw [hk2] at *
    simp only [show (2 : ℤ) - 1 = 1 by norm_num, zpow_one] at *
    first | (field_simp; ring)

theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.Holds .real := rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.Holds .complex := rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #18: one division step by `c + d x^n`. -/
theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.conditions
      rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.body
      rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.result rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, hd, -⟩ := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have hC0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hC.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b * d⁻¹)).add (h2.const_mul (-((b * c + -(a * d)) * d⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_one p hA0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_real : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_off_all_cuts : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_complex : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy_holds_complex_integer_exponents : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy, rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate]) (by simp)
    rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy_holds_complex : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy, rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate]) (by simp)
    rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy_holds_real : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy, rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate]) (by simp)
    rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy_holds_real_integer_exponents : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopy, rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate]) (by simp)
    rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion.conditions rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion.body rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion.result rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, -, -, -, -, hd⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  replace h1 := h1.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 2 3 (by decide) (by norm_num))
  have p1 := L.shift (e := 1 * 3⁻¹) (-1) 1 h1 rfl (by push_cast; norm_num) rfl
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.pow_ne h1
  have h5 := L.pow_ne p1.1
  refine ⟨⟨⟨Or.inr p1.1, h5⟩, Or.inr p1.1, mul_ne_zero h5 h2⟩, ⟨hd, hd⟩, ?_⟩
  rw [p1.2, zpow_neg_one, zpow_one]
  generalize P.pow (a + b * x ^ 2) (2 * 3⁻¹) = X at *
  field_simp
  ring

theorem rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion_holds_real : rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion_holds_complex : rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_03Rule027QuadraticBinomialToTwoThirdsOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
