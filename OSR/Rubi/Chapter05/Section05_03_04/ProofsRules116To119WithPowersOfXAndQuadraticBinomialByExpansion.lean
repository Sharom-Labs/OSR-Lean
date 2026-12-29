module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules105To120WithPowersOfXAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.VaryingCuts
import OSR.LinearCombinationOfIntegrals
import OSR.Rubi.Chapter05.Section05_03_04.ProofsWithPrincipalValuesByRotation
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [-simp] _root_.OSR.FractionalPower.toInt?_ofNat _root_.OSR.FractionalPower.toInt?_neg_ofNat _root_.OSR.FractionalPower.toInt?_one _root_.OSR.FractionalPower.toInt?_neg_one _root_.OSR.FractionalPower.toInt?_zero
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion_holds_real_with_heads_integer_exponents_aux :
    ReductionHolds FieldInterpretation.real "x" rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.conditions rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.body rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.result rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion, Defined, eval, Toolkit.toInt_real_zero FieldInterpretation.real, Toolkit.toInt_one FieldInterpretation.real, Toolkit.toInt_real_two FieldInterpretation.real, Toolkit.toInt_three FieldInterpretation.real, Toolkit.toInt_four FieldInterpretation.real, Toolkit.toInt_real_neg_one FieldInterpretation.real, Toolkit.toInt_neg_two FieldInterpretation.real, Toolkit.toInt_neg_three FieldInterpretation.real, Toolkit.toInt_neg_four FieldInterpretation.real, FieldInterpretation.real] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_real_zero FieldInterpretation.real, Toolkit.toInt_one FieldInterpretation.real, Toolkit.toInt_real_two FieldInterpretation.real, Toolkit.toInt_three FieldInterpretation.real, Toolkit.toInt_four FieldInterpretation.real, Toolkit.toInt_real_neg_one FieldInterpretation.real, Toolkit.toInt_neg_two FieldInterpretation.real, Toolkit.toInt_neg_three FieldInterpretation.real, Toolkit.toInt_neg_four FieldInterpretation.real, FieldInterpretation.real]
  · simp only [rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.integrals.map (·.1)) Φ "x" w) rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.result) =
        fun w => eval FieldInterpretation.real env (.var "a") * Φ "I1" w + eval FieldInterpretation.real env (.var "b") * Φ "I2" w := by
      funext w; simp [rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_real_zero FieldInterpretation.real, Toolkit.toInt_one FieldInterpretation.real, Toolkit.toInt_real_two FieldInterpretation.real, Toolkit.toInt_three FieldInterpretation.real, Toolkit.toInt_four FieldInterpretation.real, Toolkit.toInt_real_neg_one FieldInterpretation.real, Toolkit.toInt_neg_two FieldInterpretation.real, Toolkit.toInt_neg_three FieldInterpretation.real, Toolkit.toInt_neg_four FieldInterpretation.real]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion, eval, Toolkit.toInt_real_zero FieldInterpretation.real, Toolkit.toInt_one FieldInterpretation.real, Toolkit.toInt_real_two FieldInterpretation.real, Toolkit.toInt_three FieldInterpretation.real, Toolkit.toInt_four FieldInterpretation.real, Toolkit.toInt_real_neg_one FieldInterpretation.real, Toolkit.toInt_neg_two FieldInterpretation.real, Toolkit.toInt_neg_three FieldInterpretation.real, Toolkit.toInt_neg_four FieldInterpretation.real, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, RealFunctions.coth, RealFunctions.sech, RealFunctions.csch, Real.tanh_eq_sinh_div_cosh, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
    first | ring1 | (field_simp; ring1) | (field_simp; done) | simp

theorem rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion_holds_real_integer_exponents : rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.Holds .real := rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion_holds_real_with_heads_integer_exponents_aux

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion_holds_complex_integer_exponents : rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.Holds .complex := by
  refine two_integral_expansion_holds_with_definedness (I := FieldInterpretation.complex) rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.body
    (rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.integrals[0]!).2 (rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.integrals[1]!).2
    (.var "a") (.var "b") (by decide) (by decide) ?_
  intro env _ t hF
  refine ⟨trivial, trivial, ?_, ?_, ?_⟩
  · filter_upwards [hF] with w hw
    simp [rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion, Defined] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion, Defined] at hw ⊢
    tauto
  · simp [rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion, eval]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.4 #107: splitting into two integrals. -/
theorem rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.conditions
      rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.body rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.result
      rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.integrals := by
  intro env _ t hF
  simp [rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbci h1 h2
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow (f * t) m = W2 at *
  have hfa1 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  field_simp

theorem rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion_holds_real : rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion.HoldsForAllExponents .real :=
  rubi05_03_04Rule119XPowerTimesQuadraticBinomialPowerTimesLinearInArctanExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 5.3.4 #106, with -e d^(-1) ≥ 0. -/
def rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:106"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.var "x"))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 0)]
  priority := 206286
  description := "RUBI 5.3.4 #106"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:106" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#106"

theorem rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionNondegenerate.conditions rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionNondegenerate.body rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionNondegenerate.result rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, Hg2⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : a + I.arctan (c * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.arctan (c
      * x)⁻¹ * b) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.arctan (c * x)⁻¹ = (a + I.arctan (c * x)⁻¹ * b) by ring, ])
  simp only [hp1.2]
  have hq_1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)]; field_simp
  have hn2 : x * I.root (-1 * e * d⁻¹) 2 - 1 ≠ 0 := fun h => H9 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) * (x * I.root (-1 * e
        * d⁻¹) 2 + 1) ^ 2) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn3 : (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e
        * d⁻¹) 2 - 1) ^ 2 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : x * I.root (-1 * e * d⁻¹) 2 + 1 ≠ 0 := fun h => H9 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) ^ 2 * (x * I.root (-1 * e
        * d⁻¹) 2 + 1)) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn5 : (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e * d⁻¹) 2 + 1) ^ 2 by ring]
    exact pow_ne_zero _ hn4
  have hn6 : 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 ≠ 0 := by
    rw [show 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 = 4 * I.root (-1 * e * d⁻¹) 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3)))))) (pow_ne_zero _ H3)
  refine ⟨⟨⟨⟨⟨H6, H7⟩, hp1.1⟩, ⟨H3, (L.rootDefined_of_nonneg _ Hg2)⟩, hn3⟩, ⟨⟨H6, H7⟩, hp1.1⟩, ⟨H3,
      (L.rootDefined_of_nonneg _ Hg2)⟩, hn5⟩, ⟨⟨⟨H3, (L.rootDefined_of_nonneg _ Hg2)⟩, hn6⟩, ⟨H3,
      (L.rootDefined_of_nonneg _ Hg2)⟩, hn6⟩, ?_⟩
  have hx1 : (a + I.arctan (c * x)⁻¹ * b) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : I.root (-1 * e
      * d⁻¹) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3))))
  have hn7 : 1 + -1 * I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn8 : 1 + I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn9 : d + e * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination (d + e * x ^ 2) * h)
  have hn10 : d + e * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  have hs1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)]; field_simp
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.root (-1 * e * d⁻¹) 2 = X3 at *
  obtain rfl : e = -(d * X3 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * X3 * x = D1 at *
  generalize eD2 : 1 + X3 * x = D2 at *
  generalize eD3 : d + (-(d * X3 ^ 2)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionNondegenerate_holds_real : rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionNondegenerate.HoldsForAllExponents .real := rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionNondegenerate_holds_complex : rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section PrintedSquaredQuadraticArccot

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed nonzero coefficients already guarantee a nonzero principal square root. -/
theorem rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion_holds_complex : rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion.HoldsForAllExponents .complex := by
  have H := rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionAnyCoefficients_holds_complex
  change rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionAnyCoefficients.HoldsOnDomain _ _ _ _ rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansionAnyCoefficients.body at H
  change rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion.HoldsOnDomain _ _ _ _ rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion.body
  intro env hc x hx
  apply H env ?_ x hx
  intro c h
  change c ∈ rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion.conditions ++ [_] at h
  obtain h | h := List.mem_append.mp h
  · exact hc c h
  obtain rfl := List.mem_singleton.mp h
  have hd := (hc (.ne (.var "d") (.int 0)) (by simp [rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion])).2.2
  have he := (hc (.ne (.var "e") (.int 0)) (by simp [rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion])).2.2
  norm_num [evalWithPowers] at hd he
  let q := -1 * env "e" * (env "d")⁻¹
  have hq : q ≠ 0 := by simp [q, hd, he]
  have hR := complex_root_sq .none q
  change FieldInterpretation.complex.root q 2 ^ 2 = q at hR
  have hh : FieldInterpretation.complex.root q 2 ≠ 0 := by
    intro hh
    apply hq
    simpa [hh] using hR.symm
  norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList,
    evalWithPowers, FieldInterpretation.complex, PrincipalDomain.complex, intValue?_eq_some_iff,
    show ∃ k : ℤ, (2 : ℂ) = k from ⟨2, by norm_num⟩, hd, q, FieldInterpretation.withHeadInterpretation] at hh ⊢
  simpa only [PowerExtension.complex, Complex.cpow_neg_one] using hh

/-- With `d = e = 1`, the real source has a value but the written residual contains `√(-1)`. -/
theorem rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion_not_holds_real : ¬ rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion.HoldsForAllExponents .real := by
  let env : String → ℝ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion) rfl
    env (2 : ℝ) ?_ ?_ (rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion.integrals[0]) List.mem_cons_self ?_
  · intro c hc
    simp only [rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, evalWithPowers, evalArgumentsWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real, env, intValue?_eq_some_iff, show ∃ k : ℤ, (1 : ℝ) = k from ⟨1, by norm_num⟩]
  · have hnear : ∀ᶠ v in 𝓝 (2 : ℝ), (1 : ℝ) < v ∧ v < 3 := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hnear] with v hv
    have hx : 0 < v := by linarith [hv.1]
    have hq : 1 + v ^ 2 ≠ 0 := by positivity
    have hp : 0 < 1 + Real.arctan (v⁻¹) := by
      have := Real.arctan_pos.2 (show 0 < (v⁻¹ : ℝ) by positivity)
      linarith
    norm_num [rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, evalWithPowers, evalArgumentsWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real, env, FieldInterpretation.fn, FieldInterpretation.fnDefined, hx.ne', hq, Real.rpow_neg_one, hp]
  · norm_num [rubi05_03_04Rule116XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredExpansion, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, evalWithPowers, evalArgumentsWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real, env, intValue?_eq_some_iff]

end PrintedSquaredQuadraticArccot

end OSR.Rubi
