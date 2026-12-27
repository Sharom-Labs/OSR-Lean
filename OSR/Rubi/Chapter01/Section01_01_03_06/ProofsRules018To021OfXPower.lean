module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReciprocalSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.6 #16: rewriting as the same integral. -/
theorem rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated.conditions
      rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated.body rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated.result
      rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated_holds_real : rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated_holds_complex : rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution.x rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution.conditions rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution.body rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution.result
      rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution.integrals rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd; ⟨hv, .assoc_of_four_factors (.mul_right_swapped
    (.variable_pow_of_reciprocal_substitution K A R hv) (.app2 _ (.app2 _ (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution
    R))) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var
    rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var rfl) (by
    decide))))⟩

theorem rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution .real :=
  rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Corrected rules that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The result has f/g^n for the list's f/e^n, because (g x)^(m + n) = g^n x^n (g x)^m. -/
def rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected : CalculusRule where
  id := "integration.rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.var "e") (.var "I1")) (.app2 .mul (.app2 .mul (.var "f") (.pow (.pow (.var "g") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["g", "m", "a", "b", "n", "p", "c", "d", "q", "e", "f"]
  conditions := [.or (.int (.var "n")) (.gt (.var "g") (.int 0))]
  priority := 840
  description := "RUBI 1.1.3.6 #17"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:17" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#17"

theorem rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (pos : ∀ u v p, I.lt 0 u → P.powDefined v p → P.powDefined (u * v) p) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected.conditions rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected.body
      rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected.result rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨⟨⟨hm, hx, hp⟩, -, hq⟩, -⟩ := hF
  have hgx := L.pow.ne_zero _ _ hm
  have hn : P.powDefined (g * x) n := by
    rcases hc with ⟨k, rfl⟩ | hg
    · exact L.pow.int_defined _ k hgx
    · exact pos _ _ _ hg hx
  obtain ⟨hg, he⟩ := L.alg.mul_base g x n hc hn hx
  obtain ⟨hs, he'⟩ := L.alg.add _ _ _ hm hn
  have hg0 := L.pow_ne hg
  refine ⟨⟨⟨⟨hm, hx, hp⟩, hx, hq⟩, ⟨hs, hx, hp⟩, hx, hq⟩, ⟨hg, hg0⟩, ?_⟩
  rw [he', he]
  field_simp

theorem rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected_holds_real : rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected_holds_of_laws InterpretationLaws.real powDefined_pos_mul_real

theorem rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected_holds_complex : rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected_holds_of_laws InterpretationLaws.complex powDefined_pos_mul_complex

/-- The result has f/g^n for the list's f/e^n, because (g x)^(m + n) = g^n x^n (g x)^m. -/
def rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected : CalculusRule where
  id := "integration.rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .add (.app2 .mul (.var "e") (.var "I1")) (.app2 .mul (.app2 .mul (.var "f") (.pow (.pow (.var "g") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["g", "m", "a", "b", "n", "p", "c", "d", "q", "e", "f", "r"]
  conditions := [.or (.int (.var "n")) (.gt (.var "g") (.int 0))]
  priority := 850
  description := "RUBI 1.1.3.6 #18"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:18" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#18"

theorem rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (pos : ∀ u v p, I.lt 0 u → P.powDefined v p → P.powDefined (u * v) p) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected.conditions rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected.body
      rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected.result rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  obtain ⟨⟨⟨hm, hx, hp⟩, -, hq⟩, -, hr⟩ := hF
  have hgx := L.pow.ne_zero _ _ hm
  have hn : P.powDefined (g * x) n := by
    rcases hc with ⟨k, rfl⟩ | hg
    · exact L.pow.int_defined _ k hgx
    · exact pos _ _ _ hg hx
  obtain ⟨hg, he⟩ := L.alg.mul_base g x n hc hn hx
  obtain ⟨hs, he'⟩ := L.alg.add _ _ _ hm hn
  have hg0 := L.pow_ne hg
  have hE := L.pow.ne_zero _ _ hr
  have hr1 := L.shift 1 (-1) hr rfl (e := r + -1 * 1) (by push_cast; ring) rfl
  refine ⟨⟨⟨⟨⟨hm, hx, hp⟩, hx, hq⟩, hx, hr1.1⟩, ⟨⟨hs, hx, hp⟩, hx, hq⟩, hx, hr1.1⟩, ⟨hg, hg0⟩, ?_⟩
  rw [he', he, hr1.2, zpow_one, zpow_neg_one]
  linear_combination (P.pow (g * x) m * P.pow (a + b * P.pow x n) p * P.pow (c + d * P.pow x n) q *
    P.pow (e + f * P.pow x n) r) * (mul_inv_cancel₀ hE +
      f * P.pow x n * (e + f * P.pow x n)⁻¹ * mul_inv_cancel₀ hg0)

theorem rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected_holds_real : rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected_holds_of_laws InterpretationLaws.real powDefined_pos_mul_real

theorem rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected_holds_complex : rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected_holds_of_laws InterpretationLaws.complex powDefined_pos_mul_complex

end

end OSR.Rubi
