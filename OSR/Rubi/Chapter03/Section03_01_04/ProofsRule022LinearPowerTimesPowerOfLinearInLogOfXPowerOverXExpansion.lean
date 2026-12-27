module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
public import OSR.Toolkit.LinearCombination
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: rules that split into two integrals -/

namespace OSR.Rubi
section
open OSR OSR.Calculus

/-- `rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionMonomial` with RUBI's own conditions, for integer exponents. -/
def rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionMonomialNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionMonomialNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.var "e") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.var "q") (.int 0),
    .int (.app2 .mul (.int 2) (.var "q"))]
  priority := 2460
  description := "Split (d + e x)^q (a + b log(c x^n))^p / x (RUBI 3.1.4)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:16" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#16"

/-- `rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion` with RUBI's own conditions, for integer exponents. -/
def rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "d") (.var "I1")) (.app2 .mul (.var "e") (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.var "q") (.int 0),
    .int (.app2 .mul (.int 2) (.var "q"))]
  priority := 2400
  description := "Split (d + e x)^q (a + b log(c x^n))^p / x"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:15" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#15"

end
end OSR.Rubi

namespace OSR.Rubi
section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `(d + e x)^q = d (d + e x)^(q-1) + e x (d + e x)^(q-1)` for `q ≥ 1`. -/
theorem rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.conditions rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.body rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.result
      rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.var "q") (.int 0)) (by simp [rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate])
  rcases hkq : I.toInt? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hkq] at h
  have hq := Toolkit.eq_intCast_of_toInt hkq
  have hpos : 0 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgt
    rw [hq] at hgt
    have h' : I.lt ((0 : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hq1 : I.toInt? (env "q" + -1) = some (q - 1) :=
    (I.toInt?_eq _ _).2 (by rw [hq]; push_cast; ring)
  have hq1n : ¬ q - 1 < 0 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hkq, hq1, hq1n] at hw ⊢
      exact ⟨hw.1.2, hw.2⟩
    · filter_upwards [hF] with w hw
      simp [rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hkq, hq1, hq1n] at hw ⊢
      exact hw.1.2
  · exact Eventually.of_forall fun _ => by simp [rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined]
  · simp only [rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.integrals.map (·.1)) Φ "x" w)
        rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.result) = fun w => env "d" * Φ "I1" w + env "e" * Φ "I2" w := by
      funext w
      simp [rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    have ht0 : t ≠ 0 := by
      simp [rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, Toolkit.toInt_neg_one I] at ht
      exact ht.2
    simp [rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, eval, hkq, hq1, Toolkit.toInt_neg_one I]
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, q = (j : ℤ) + 1 := ⟨(q - 1).toNat, by omega⟩
    generalize (match I.toInt? (env "p") with
      | some n => (env "a" + env "b" * I.ln (env "c" * match I.toInt? (env "n") with
          | some n => t ^ n
          | none => 0)) ^ n
      | none => 0) = P
    rw [add_sub_cancel_right, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_natCast, pow_succ]
    field_simp

theorem rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.Holds .real :=
  rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_complex_integer_exponents : rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.Holds .complex :=
  rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

/-- RUBI 3.1.4 #16 is the same statement as 3.1.5 #15. -/
theorem rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionMonomialNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionMonomialNondegenerate.Holds .real := rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real_integer_exponents

theorem rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionMonomialNondegenerate_holds_complex_integer_exponents : rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionMonomialNondegenerate.Holds .complex := rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_complex_integer_exponents

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.conditions rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.body
      rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.result rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "p" = p at *
  have H : P.powDefined (d + e * x) q := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hx : x ≠ 0 := by tauto
  simp only [L.powDefined_sub_one_iff, L.pow_sub_one h0]
  refine ⟨by tauto, ?_⟩
  field_simp

theorem rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_real : rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.HoldsForAllExponents .real := rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_of_laws InterpretationLaws.real

theorem rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_off_all_cuts : rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.HoldsOffAllCuts .complex := rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_complex : rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_off_all_cuts

theorem rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionMonomial_holds_real : rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionMonomial.HoldsForAllExponents .real :=
  rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_real

theorem rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionMonomial_holds_complex : rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionMonomial.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_01_04Rule022LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_off_all_cuts

end
end OSR.Rubi
