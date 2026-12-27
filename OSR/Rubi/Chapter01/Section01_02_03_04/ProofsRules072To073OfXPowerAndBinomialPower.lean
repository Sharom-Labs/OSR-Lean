module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.4 #73: rewriting as another integral. -/
theorem rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions
      rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result
      rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hi1, ho1, hi2, ho2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = W1 at *
  generalize P.pow (d + e * P.pow t n) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz6 : a + b * W5 + c * W4 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

theorem rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Rule073XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex StrictOrderLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Integrate the release rule as printed under its source conditions., with c d^2 + a e^2 ≠ 0. -/
def rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:72"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "n")) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.pow (.var "f") (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.var "p")))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  conditions := [.eq (.var "n2") (.app2 .mul (.int (2)) (.var "n")), .int (.var "n"), .gt (.var "n") (.int (0)), .gt (.int (-1)) (.var "p"), .gt (.var "m") (.int (0)),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  independent := ["a", "c", "d", "e", "f", "m", "n", "n2", "p"]
  priority := 1900
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#72", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

theorem rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.conditions rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.body rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.result rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, -, Hg2, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2 * k1) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H1)
      (by push_cast; ring) (rfl)
  have hz2 : f ^ (-k1) = (f ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (f * x) ^ (-k1) = (f ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz2, hz3]
  have hp4 := L.shift (v := f * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (f * x) m * ((f ^ k1)⁻¹ * (x ^ k1)⁻¹)) 1 (-k1) H6 rfl
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true] at H8 H10 ⊢
  have hp5 := L.shift (v := a + c * (x ^ k1) ^ 2) (e := p + 1) (r := P.pow (a + c * (x ^ k1) ^ 2) p * (a + c * (x ^ k1) ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp5.2, and_true]
  refine ⟨⟨⟨⟨hp4.1, hp2.1⟩, hp1.1, H8⟩, ⟨hp4.1, hp1.1, hp5.1⟩, hp2.1, H10⟩, ⟨⟨hp3.1, H5⟩, hp3.1, H5⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (a + c * X2 ^ 2) p = X4 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_real : rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_complex : rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.3.4 #68, with c d^2 + a e^2 ≠ 0. -/
def rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "n")) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")) (.pow (.var "f") (.var "n"))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)]
  priority := 11947
  description := "RUBI 1.2.3.4 #68"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:68" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#68"

theorem rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate.conditions rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate.body rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate.result rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p,
      env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, -, Hg2, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7, H8⟩, H9, H10⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H1)
      (by ring) (rfl)
  have hz2 : f ^ (-k1) = (f ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (f * x) ^ (-k1) = (f ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show f * x = f * x by ring, mul_zpow, hz2, hz3]
  have hp4 := L.shift (v := f * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (f * x) m * ((f ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H6 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H8 H10 ⊢
  have hp5 := L.shift (v := a + c * (x ^ k1) ^ 2) (e := p + 1) (r := P.pow (a + c
      * (x ^ k1) ^ 2) p * (a + c * (x ^ k1) ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp5.2]
  refine ⟨⟨⟨⟨hp4.1, hp2.1⟩, hp1.1, H8⟩, ⟨hp4.1, hp1.1, hp5.1⟩, hp2.1, H10⟩, ⟨⟨hp3.1, H5⟩, hp3.1,
      H5⟩, ?_⟩
  have hx1 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize f ^ k1 = X3 at *
  generalize P.pow (a + c * X2 ^ 2) p = X4 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_real : rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate.HoldsForAllExponents .real := rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_complex : rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_04Rule072XPowerTimesBinomialPowerOverBinomialExpansionListCopyNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
