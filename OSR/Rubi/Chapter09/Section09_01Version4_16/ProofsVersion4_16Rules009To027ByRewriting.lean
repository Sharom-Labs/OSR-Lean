module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_01Version4_16.StatedVersion4_16Rules009To027
public import OSR.Toolkit.LinearCombinationFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules002To003OfTrinomialPowerByRewriting
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 9.1List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 9.1 #9 when 2 c ≠ 0 -/
def rubi09_01Version4_16Rule009LinearClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi09_01Version4_16Rule009LinearClosedFormNondegenerate"; legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.var "a") (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))))
  independent := ["a", "b", "c"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)]
  priority := 7010
  description := "RUBI 9.1 #9 when 2 c ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:9 Miscellaneous/9.1 Integrand simplification rules:9" "9 Miscellaneous/9.1 Integrand simplification rules.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **9.1 #9** with `2 c ≠ 0`. -/
theorem rubi09_01Version4_16Rule009LinearClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi09_01Version4_16Rule009LinearClosedFormNondegenerate.conditions rubi09_01Version4_16Rule009LinearClosedFormNondegenerate.body
      rubi09_01Version4_16Rule009LinearClosedFormNondegenerate.result := by
  intro env hc t hF
  have hc2 : (2 : 𝕜) * env "c" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))
      (by simp [rubi09_01Version4_16Rule009LinearClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hE : ∀ w, eval I (Function.update env "x" w) rubi09_01Version4_16Rule009LinearClosedFormNondegenerate.result =
      env "a" * (env "b" + env "c" * w) ^ 2 * (2 * env "c")⁻¹ := by
    intro w
    simp [rubi09_01Version4_16Rule009LinearClosedFormNondegenerate, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
  refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
  · simp [rubi09_01Version4_16Rule009LinearClosedFormNondegenerate, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hc2]
  · rw [show (fun w => eval I (Function.update env "x" w) rubi09_01Version4_16Rule009LinearClosedFormNondegenerate.result) =
        fun w => env "a" * (env "b" + env "c" * w) ^ 2 * (2 * env "c")⁻¹ from funext hE]
    refine ((((((hasDerivAt_id' t).const_mul (env "c")).const_add (env "b")).pow 2).const_mul
      (env "a")).mul_const _).congr_deriv ?_
    have hc0 : env "c" ≠ 0 := right_ne_zero_of_mul hc2
    have h20 : (2 : 𝕜) ≠ 0 := left_ne_zero_of_mul hc2
    simp [rubi09_01Version4_16Rule009LinearClosedFormNondegenerate, eval]
    field_simp

theorem rubi09_01Version4_16Rule009LinearClosedFormNondegenerate_holds_real_integer_exponents : rubi09_01Version4_16Rule009LinearClosedFormNondegenerate.Holds .real :=
  rubi09_01Version4_16Rule009LinearClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi09_01Version4_16Rule009LinearClosedFormNondegenerate_holds_complex_integer_exponents : rubi09_01Version4_16Rule009LinearClosedFormNondegenerate.Holds .complex :=
  rubi09_01Version4_16Rule009LinearClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi09_01Version4_16Rule009LinearClosedForm_holds_complex_integer_exponents : rubi09_01Version4_16Rule009LinearClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi09_01Version4_16Rule009LinearClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi09_01Version4_16Rule009LinearClosedForm, rubi09_01Version4_16Rule009LinearClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "c") (.int 0)) (by simp [rubi09_01Version4_16Rule009LinearClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi09_01Version4_16Rule009LinearClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi09_01Version4_16Rule009LinearClosedForm_holds_real_integer_exponents : rubi09_01Version4_16Rule009LinearClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi09_01Version4_16Rule009LinearClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "c")) (.int 0))]
    (by simp [rubi09_01Version4_16Rule009LinearClosedForm, rubi09_01Version4_16Rule009LinearClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "c") (.int 0)) (by simp [rubi09_01Version4_16Rule009LinearClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi09_01Version4_16Rule009LinearClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting, rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting, rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate, rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewritingNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : LogarithmLaws I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting.conditions rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting.body rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting.result rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "n" = n, env "m" = m, env "c" = c,
      env "d" = d, env "j" = j, env "p" = p at *
  obtain ⟨hj, hp, hq, ha, hd, -, hb, -⟩ := hc
  subst hj hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have hd0 : d ≠ 0 := fun h => (L.root_of_pos _ (L.lt_neg _ hd)).2 (by rw [h, neg_zero])
  have p1 := L.shift (e := 2 * n) 2 0 h1 rfl (by push_cast; ring) rfl
  have he : I.lt 0 (-d * (b * b)⁻¹) :=
    L.lt_mul _ _ (L.lt_neg _ hd) (L.lt_inv _ (L.mul_self_pos b hb))
  have h5 : c + d * P.pow x (2 * n) =
      -d * (b * b)⁻¹ * ((a + b * P.pow x n) * (a + -1 * b * P.pow x n)) := by
    rw [p1.2, zpow_zero, mul_one, zpow_ofNat]
    field_simp
    linear_combination hq
  rw [h5] at h4 ⊢
  obtain ⟨h6, h7, h8⟩ := L.scale _ _ _ (.inr he) h4
  have h9 := L.conj (a + b * P.pow x n) (a + -1 * b * P.pow x n) a a (-1 * m) (.inr ⟨ha,
      ha⟩) (by ring)
  obtain ⟨-, h10⟩ := h9.1.1 h7
  obtain ⟨h11, h12⟩ := L.pow_inv_of_pos he (L.powDefined_of_pos (p := m) he)
  have p2 := L.shift (e := -1 * m) (-1) 0 h2 rfl (by push_cast; ring) rfl
  have p3 := L.shift (e := -1 * m) (-1) 0 (L.powDefined_of_pos (p := m) he) rfl (by push_cast; ring) rfl
  have h13 := L.pow_ne h2
  have h14 := L.pow_ne (L.powDefined_of_pos (p := m) he)
  rw [h8, h9.2 h7, p2.2, p3.2, show -1 * b ^ 2 * d⁻¹ = (-d * (b * b)⁻¹)⁻¹ by field_simp, h12]
  refine ⟨⟨h1, h10⟩, ⟨hd0, h11⟩, ?_⟩
  rw [zpow_zero, zpow_zero, mul_one, mul_one, zpow_neg_one, zpow_neg_one]
  field_simp

theorem rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting_holds_real : rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi09_01Version4_16Rule025FunctionTimesTwoBinomialPowersRewriting_holds_of_laws LogarithmLaws.real

theorem rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting.conditions rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting.body rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting.result rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H4)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hn2 : b + 2 * c * x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) * ((b + 2 * c
        * x) / (4 * c)) by (field_simp; ring), h, zero_mul])
  have hz1 : (b + 2 * c * x) ^ (2 * k1) = ((b + 2 * c
      * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero,
      mul_one])
  have hz2 : (2 : 𝕜) ^ (-(2
      * k1)) = (((2 : 𝕜) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c
      * x ^ 2) (e := (k1 : 𝕜)) (r := ((b + 2 * c * x) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹
      * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ hF)
      (by ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) ^ (2 : ℤ)
          * (2 : 𝕜) ^ (-2 : ℤ) * c ^ (-1 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul (b + 2 * c * x), ← zpow_mul (2 : 𝕜), ← zpow_mul c,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c * x) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hp2 := L.pow_eq_of_zpow_eq (v := b * 2⁻¹ + c * x) (e := 2 * (k1 : 𝕜)) (r := ((b + 2 * c
      * x) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b * 2⁻¹ + c * x = (b + 2 * c * x) * (2 : 𝕜) ^ (-1 : ℤ) by (field_simp), mul_zpow,
          ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H4)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  exact ⟨hp2.1, hp3.1, (zpow_ne_zero k1 H4)⟩

theorem rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting_holds_real : rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting.HoldsForAllExponents .real := rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting_holds_off_all_cuts : rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting.HoldsOffAllCuts .complex := rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting_holds_complex : rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting_holds_off_all_cuts

end

end OSR.Rubi
