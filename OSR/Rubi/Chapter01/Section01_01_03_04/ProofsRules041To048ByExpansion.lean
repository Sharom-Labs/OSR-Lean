module

public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.LinearCombinationRoots

import OSR.Toolkit.CubeRootCubic
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.LogAbs
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.4 #44: splitting into two integrals. -/
theorem rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion.conditions
      rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion.body rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion.result
      rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, ho1, -, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hba.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n)) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * P.pow x (n) = 0 ∨ P.powDefined (a + b * P.pow x n) (-1) := by
    filter_upwards [hba, hbb, hbc, hbi] with x hba hbb hbc hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbi0 := K.ne_zero _ _ hbi
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * P.pow x (n) = 0 ∨ P.powDefined (c + d * P.pow x n) (-1) := by
    filter_upwards [hba, hbb, hbc, hbi] with x hba hbb hbc hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbi0 := K.ne_zero _ _ hbi
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp1 : P.pow (e * t) (m + (-n)) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (0) (m + (-n)) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  simp only [hmp]
  clear hba hbb hbc hbi hd1 h1 h2 hp1
  generalize P.pow (e * t) (m + (-n)) = W1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  generalize P.pow e n = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * W3 = z4 at *
  generalize hz5 : c + d * W3 = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz4 hz5
  grind

theorem rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion_holds_real : rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

theorem rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion_holds_complex : rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion.HoldsForAllExponents .complex :=
  rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.1.3.4 #80, with d c^(-1) > 0. -/
def rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:80"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 4) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.pow (.app2 .mul (.int 12) (.var "b")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 12) (.var "b")) (.var "c")) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.int 8) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.int 4) (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x"))) (.app2 .mul (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 8) (.var "b")) (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 0)]
  priority := 201238
  description := "RUBI 1.1.3.4 #80"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:80" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#80"

theorem rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate.conditions rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate.body rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate.result rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, hq, ha, hb, hc0, hd, -, hdc⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.powDefined_of_pos (p := 3⁻¹) hdc
  have h4 := L.root_power_pow_eq_self h3 3 (by norm_num)
  have h7 := L.pow_ne h3
  generalize P.pow (d * c⁻¹) 3⁻¹ = q at *
  obtain rfl : d = c * q ^ 3 := by rw [h4]; field_simp
  obtain rfl : a = -(8 * b) / q ^ 3 := (eq_div_iff (pow_ne_zero 3 h7)).2 (mul_left_cancel₀ hc0 (by linear_combination hq))
  generalize I.root (c + c * q ^ 3 * x ^ 3) 2 = X at *
  obtain ⟨h8, h9⟩ := mul_ne_zero_iff.1 h2
  have e1 : -(8 * b) / q ^ 3 + b * x ^ 3 =
      -b * ((2 + -1 * q * x) * (4 + 2 * q * x + q ^ 2 * x ^ 2)) / q ^ 3 := by field_simp; ring
  rw [e1] at h8
  have h10 := (div_ne_zero_iff.1 h8).1
  obtain ⟨-, h11⟩ := mul_ne_zero_iff.1 h10
  obtain ⟨h12, h13⟩ := mul_ne_zero_iff.1 h11
  have e2 : 8 * c + -1 * (c * q ^ 3) * x ^ 3 =
      c * ((2 + -1 * q * x) * (4 + 2 * q * x + q ^ 2 * x ^ 2)) := by ring
  have h4b : (4 : 𝕜) * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have h12b : (12 : 𝕜) * b ≠ 0 := mul_ne_zero (by norm_num) hb
  refine ⟨⟨⟨h1, mul_ne_zero (e2 ▸ mul_ne_zero hc0 h11) h9⟩, ⟨⟨hc0, Or.inr h3⟩, ⟨⟨hc0, Or.inr h3⟩,
      h1⟩, mul_ne_zero h12 h9⟩,
    ⟨⟨hc0, Or.inr h3⟩, hc0, Or.inr h3⟩, ⟨⟨⟨hc0, Or.inr h3⟩, hc0, Or.inr h3⟩, h1⟩,
        mul_ne_zero h13 h9⟩,
    ⟨⟨⟨⟨hc0, Or.inr h3⟩, h4b⟩, ⟨hc0, Or.inr h3⟩, h12b⟩, mul_ne_zero h12b hc0⟩, ?_⟩
  rw [e1, e2]
  generalize eA : 2 + -1 * q * x = A at *
  generalize eB : 4 + 2 * q * x + q ^ 2 * x ^ 2 = B at *
  field_simp
  subst eA eB
  ring

theorem rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate_holds_real : rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate_holds_complex : rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Normalize the cubic substitution using `B / (B²)^(1/3)` for the nonzero
coefficient `B`, so no power is taken of a negative base. The logarithms
are continued with absolute values. -/
def rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm with
  id := "integration.rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 2))) (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.int 6) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 3))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))) (.app1 .arctan (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int 2) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "c") (.int (-1)))) (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))))))))
  description := "Normalized cubic-binomial antiderivative with real logarithms of absolute values" }

def rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = c = d = 1`, `b = 2`, at `x = 0`. -/
theorem rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAbsoluteValueForm.heads rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAbsoluteValueForm.body rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAbsoluteValueForm, rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_thirds E u).1
  have p2 := fun u => (real_with_heads_pow_defined_thirds E u).2.1
  have p3 := fun u => (real_with_heads_pow_defined_thirds E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [one_third_int_or_iff, or_iff_of_two_thirds_not_int, inv_three_int_or_iff, pr, p1, p2, p3, ar, ad, realWithHeads_lt, lr, ld, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨det0, a0, _, c0, _⟩ := hc
  have KBase0 : (b * c - a * d) * c⁻¹ ≠ 0 := by
    apply mul_ne_zero _ (inv_ne_zero c0)
    simpa only [sub_eq_add_neg, neg_one_mul, neg_mul, one_mul] using det0
  simp only [neg_one_mul, neg_mul, show -(1 * (a * d)) = -(a * d) by rw [one_mul], ← sub_eq_add_neg] at ⊢
  generalize eB : (b * c - a * d) * c⁻¹ = B at *
  have BC : B * c = b * c - a * d := by rw [← eB, mul_assoc, inv_mul_cancel₀ c0, mul_one]
  have B0 : B ≠ 0 := KBase0
  have B2 : 0 < B ^ 2 := sq_pos_of_ne_zero B0
  obtain ⟨A3, _, _, A0, _⟩ := rpow_thirds B2
  let A := (B ^ 2) ^ (1 * 3⁻¹ : ℝ)
  have k0' : B * A⁻¹ ≠ 0 := mul_ne_zero B0 (inv_ne_zero A0.ne')
  have hA : A ^ 3 = B ^ 2 := A3
  have k3' : (B * A⁻¹) ^ 3 = B := by
    rw [mul_pow, inv_pow, hA]
    field_simp [B0]
  generalize (B * ((B ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹) = k at *
  have k0 : k ≠ 0 := k0'
  have k3 : k ^ 3 = B := k3'
  have kc : k ^ 3 * c = b * c - a * d := by rw [k3, BC]
  let W (v : ℝ) := (a + b * v ^ 3) ^ (1 * 3⁻¹ : ℝ)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 3 ∧ c + d * v ^ 3 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    tauto
  have factor (v : ℝ) (hw : W v ^ 3 = a + b * v ^ 3) :
      c * (W v ^ 3 - k ^ 3 * v ^ 3) = a * (c + d * v ^ 3) := by
    linear_combination c * hw - v ^ 3 * kc
  have rad (v : ℝ) (hw : W v ^ 3 = a + b * v ^ 3) (hv : c + d * v ^ 3 ≠ 0) :
      W v ^ 3 - k ^ 3 * v ^ 3 ≠ 0 := by
    intro z
    apply mul_ne_zero a0 hv
    rw [← factor v hw, z, mul_zero]
  obtain ⟨htQ, htJ⟩ := hF'.self_of_nhds
  have slopes (v : ℝ) (hQ : 0 < a + b * v ^ 3) (hJ : c + d * v ^ 3 ≠ 0) :=
    let H := hasDerivAt_cubic_cube_root hQ
    cubic_binomial_substitution_slopes (W := W) (x := v) H.2.1 H.2.2
      (by change W v ^ 2 * (b * v ^ 2 / W v ^ 2) = _; field_simp [show W v ≠ 0 from H.1.ne'])
      H.1.ne' (rad v H.2.1 hJ)
  have H := hasDerivAt_cubic_cube_root htQ
  have hS := slopes t htQ htJ
  refine ⟨_, _, hS.2.2.2.const_mul (c * k ^ 2)⁻¹, ?_, ?_⟩
  · rw [(rpow_thirds htQ).2.1]
    change t * (W t ^ 2 * (c + d * t ^ 3))⁻¹ =
      (c * k ^ 2)⁻¹ * (k ^ 2 * a * t / (W t ^ 2 * (W t ^ 3 - k ^ 3 * t ^ 3)))
    have w0 : W t ≠ 0 := H.1.ne'
    have z0 := rad t H.2.1 htJ
    have e := factor t H.2.1
    generalize W t ^ 3 - k ^ 3 * t ^ 3 = z at z0 e ⊢
    generalize c + d * t ^ 3 = J at htJ e ⊢
    field_simp [w0, htJ, z0, k0, c0]
    linear_combination t * e
  · filter_upwards [hF'] with v ⟨hQ, hJ⟩
    have hW : 0 < W v := Real.rpow_pos_of_pos hQ _
    have R0 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have S := slopes v hQ hJ
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | positivity |
        (first | simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, W] using S.1 |
                 simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, W] using S.2.1)
    · simp only [sub_eq_add_neg, neg_one_mul, neg_mul, one_mul, W]

end OSR.Rubi
