module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_03_04.Lemmas.CubicSquareRootAwayFromBranchCuts
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexCubicBinomialCubeRoot
import OSR.Toolkit.ComplexCubicBinomialSquareRoot
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.CubeRootCubic
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.LogAbs
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.ThreeHalves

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

theorem rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion_holds_complex : rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate_holds_complex : rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionNondegenerate_holds_of_laws InterpretationLawsNearPoint.complex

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

namespace OSR.Rubi

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Keep the printed expression, ask for a value of the printed cube root, and leave out the cuts of the inverse tangents. -/
def rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm with
  id := rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.conditions ++ [.defined (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))]
  offCutComplex := [.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "c") (.int 2)) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.var "c") (.int 2))) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.var "c") (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.var "c") (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))) (.int 2)))]
  description := "Antiderivative with the square root of a cubic binomial, off the cuts of its inverse tangents" }

def rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

/-- Instance: `a = 4`, `b = c = d = 1`, at `x = 1 + i`. -/
theorem rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  cubic_square_root_four_positive_printed_form_holds_away_from_branch_cuts rfl rfl rfl rfl rfl rfl rfl

/-- The antiderivative with real logarithms in place of the printed inverse hyperbolic tangents, which have no real value where their arguments pass `±1`. -/
def rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormRealLogarithmsCorrected : CalculusRule := { rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm with
  id := rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.id ++ "RealLogarithmsCorrected"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 9) (.pow (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.int 2))) (.var "b")) (.app2 .root (.var "c") (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "c") (.int 2)) (.int (-1)))))) (.app2 .mul (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))) (.app1 .ln (.app2 .add (.app2 .add (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")) (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.app2 .mul (.int 2) (.pow (.int 2) (.pow (.int 3) (.int (-1))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 3) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "c") (.int 2)) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))))))) (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "c") (.int 2)) (.int (-1)))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "c") (.int 2)) (.int (-1)))) (.int (-1)))))))))
  description := "Antiderivative with real logarithms for a d = 4 b c" }

def rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormRealLogarithmsCorrected.heads : List HeadSemantics := []

/-- Instance: `a = 4`, `b = c = d = 1`, at `x = 1`. -/
theorem rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormRealLogarithmsCorrected_holds_real : rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormRealLogarithmsCorrected.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormRealLogarithmsCorrected.heads .real := .of_off_all_cuts_real <|
  cubic_square_root_four_positive_logarithms_hold_real rfl rfl rfl rfl rfl rfl rfl

/-- 1.1.3.4 #78 fails over ℝ at `a = 4`, `b = c = d = 1` and `x = 0`: the integrand is defined there, and the argument of the first printed
`arctanh`, `√(c + d x³)/√c`, is 1. -/
theorem rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_not_holds_real : ¬rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, -⟩ := root_quadratic_readings_real
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "a" then 4 else 1) 0 ?_ ?_ fun h => ?_
  · dsimp only [rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, toInt, lt, p3, Real.rpow_neg_one, Real.rpow_ofNat, Real.rpow_natCast, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, one_mul, true_or, true_and, and_true]
    norm_num
  · dsimp only [rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, lt, p3, Real.rpow_neg_one, Real.rpow_ofNat, Real.rpow_natCast, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      or_iff_of_two_thirds_not_int, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℝ => 1 + v ^ 3) 0 := by fun_prop
    have c2 : ContinuousAt (fun v : ℝ => 4 + v ^ 3) 0 := by fun_prop
    filter_upwards [c1.eventually (lt_mem_nhds (a := 0) (by norm_num)), c2.eventually_ne (show (4 + 0 ^ 3 : ℝ) ≠ 0 from by norm_num)] with v h1 h2
    exact ⟨(real_root_defined_two _).2 h1.le, mul_ne_zero h2 (Real.sqrt_ne_zero'.2 h1)⟩
  · dsimp only [rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm] at h
    read_rule at h
    replace h := h.1.1.1.1.2.2
    simp only [pr] at h
    change _ < _ ∧ √_ * (√1) ^ (-1 : ℝ) < 1 at h
    norm_num at h

/-- 1.1.3.4 #78 fails over ℂ at `a = 4`, `b = c = d = 1` and `x = 0`: the integrand is defined there, and the argument of the first printed
`arctanh`, `√(c + d x³)/√c`, is 1. -/
theorem rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_not_holds_complex : ¬rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  refine not_holdsForAllExponents_of_result_not_defined (x := "x") rfl rfl (fun s => if s = "a" then 4 else 1) (by constants_off_cuts [rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]) 0 ?_ ?_ fun h => ?_
  · dsimp only [rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, one_mul, true_or, true_and, and_true]
    norm_num
  · dsimp only [rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => 1 + v ^ 3) 0 := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 4 + v ^ 3) 0 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])),
      c2.eventually_ne (show (4 + 0 ^ 3 : ℂ) ≠ 0 from by norm_num)] with v h1 h2
    exact ⟨.inl h1, mul_ne_zero h2 (fun h => Complex.slitPlane_ne_zero h1 ((complex_sqrt_eq_zero _).1 h))⟩
  · dsimp only [rubi01_01_03_04Rule046XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm] at h
    read_rule at h
    replace h := h.1.1.1.1.2.2
    simp only [pr, sq] at h
    change _ ∧ _ - _ ∈ Complex.slitPlane at h
    norm_num [complex_sqrt_one] at h

/-- Keep the printed expression, ask for a value of the printed cube root, and leave out the cuts of the inverse tangents. -/
def rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm with
  id := rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.conditions ++ [.defined (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))]
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.int (-1)))) (.int 2))]
  description := "Antiderivative with the square root of a cubic binomial, off the cuts of its inverse tangents" }

def rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

/-- Instance: `a = 4`, `b = 1`, `c = d = -1`, at `x = 1 + i`. -/
theorem rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  cubic_square_root_four_negative_printed_form_holds_away_from_branch_cuts rfl rfl rfl rfl rfl rfl rfl

/-- The antiderivative with real logarithms in place of the printed inverse hyperbolic tangents, which have no real value where their arguments pass `±1`. -/
def rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormRealLogarithmsCorrected : CalculusRule := { rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm with
  id := rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.id ++ "RealLogarithmsCorrected"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 9) (.pow (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.int 2))) (.var "b")) (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))))) (.int (-1)))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))) (.int (-1)))))) (.int (-1)))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 3) (.app1 .arctan (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.pow (.int 3) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "c")) (.int 2)) (.int (-1)))) (.int (-1)))))))))
  description := "Antiderivative with real logarithms for a d = 4 b c" }

def rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormRealLogarithmsCorrected.heads : List HeadSemantics := []

/-- Instance: `a = 4`, `b = 1`, `c = d = -1`, at `x = -2`. -/
theorem rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormRealLogarithmsCorrected_holds_real : rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormRealLogarithmsCorrected.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormRealLogarithmsCorrected.heads .real := .of_off_all_cuts_real <|
  cubic_square_root_four_negative_logarithms_hold_real rfl rfl rfl rfl rfl rfl rfl

/-- 1.1.3.4 #79 fails over ℝ at `a = -4`, `b = d = 1`, `c = -1` and `x = 2`: the integrand is defined there, and the printed `(d/c)^(1/3)` is
`(-1)^(1/3)`, which has no value. -/
theorem rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_not_holds_real : ¬rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, -⟩ := root_quadratic_readings_real
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "a" then (-4) else if s = "c" then -1 else 1) 2 ?_ ?_ fun h => ?_
  · dsimp only [rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, toInt, lt, p3, Real.rpow_neg_one, Real.rpow_ofNat, Real.rpow_natCast, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, one_mul, true_or, true_and, and_true]
    norm_num
  · dsimp only [rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, lt, p3, Real.rpow_neg_one, Real.rpow_ofNat, Real.rpow_natCast, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      or_iff_of_two_thirds_not_int, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℝ => -1 + v ^ 3) 2 := by fun_prop
    have c2 : ContinuousAt (fun v : ℝ => -4 + v ^ 3) 2 := by fun_prop
    filter_upwards [c1.eventually (lt_mem_nhds (a := 0) (by norm_num)), c2.eventually_ne (show (-4 + 2 ^ 3 : ℝ) ≠ 0 from by norm_num)] with v h1 h2
    exact ⟨(real_root_defined_two _).2 h1.le, mul_ne_zero h2 (Real.sqrt_ne_zero'.2 h1)⟩
  · dsimp only [rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm] at h
    read_rule at h
    replace h := h.1.1.1.1.1.2.2
    simp only [pr, toInt, Real.rpow_neg_one, p3, intValue?_eq_some_iff, inv_three_int_or_iff] at h
    norm_num at h

/-- 1.1.3.4 #79 fails over ℂ at `a = -4`, `b = d = 1`, `c = -1` and `x = 2`: the integrand is defined there, and the printed `(d/c)^(1/3)` is
`(-1)^(1/3)`, which has no value. -/
theorem rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_not_holds_off_all_cuts : ¬rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.HoldsOffAllCuts .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "a" then (-4) else if s = "c" then -1 else 1) 2 ?_ ?_ fun h => ?_
  · dsimp only [rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, one_mul, true_or, true_and, and_true]
    norm_num
  · dsimp only [rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => -1 + v ^ 3) 2 := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => -4 + v ^ 3) 2 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])),
      c2.eventually_ne (show (-4 + 2 ^ 3 : ℂ) ≠ 0 from by norm_num)] with v h1 h2
    exact ⟨.inl h1, mul_ne_zero h2 (fun h => Complex.slitPlane_ne_zero h1 ((complex_sqrt_eq_zero _).1 h))⟩
  · dsimp only [rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm] at h
    read_rule at h
    replace h := h.1.1.1.1.1.2.2
    simp only [pr, toInt, Complex.cpow_neg_one, complexWithHeads_powDefined_third_iff, intValue?_eq_some_iff, inv_three_int_or_iff] at h
    norm_num [Complex.slitPlane] at h

/-- At `a = 4`, `b = 1`, `c = d = -1` and `x = -2`, the first inverse hyperbolic tangent has argument `√7/√3` on its cut. -/
theorem rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_not_holds_complex : ¬rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  let env : String → ℂ := fun s => if s = "a" then 4 else if s = "c" ∨ s = "d" then -1 else 1
  have hK : rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm, env, Complex.cpow_neg_one, Complex.cpow_ofNat,
      Complex.mem_slitPlane_iff]
  refine not_holdsForAllExponents_of_result_not_defined rfl rfl env hK (-2) ?_ ?_ fun h => ?_
  · dsimp only [rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, one_mul, true_or, true_and, and_true]
    norm_num [env]
  · dsimp only [rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, one_mul, true_or, true_and, and_true, or_self, env, String.reduceEq, ite_true, ite_false]
    have c1 : ContinuousAt (fun v : ℂ => -1 + -1 * v ^ 3) (-2) := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 4 + v ^ 3) (-2) := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])),
      c2.eventually_ne (show (4 + (-2) ^ 3 : ℂ) ≠ 0 from by norm_num)] with v h1 h2
    exact ⟨.inl h1, mul_ne_zero h2 (fun h => Complex.slitPlane_ne_zero h1 ((complex_sqrt_eq_zero _).1 h))⟩
  · dsimp only [rubi01_01_03_04Rule047XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm] at h
    read_rule at h
    simp only [pr, pn, toInt, sq, sr, ac, ad, Complex.cpow_neg_one, Complex.cpow_ofNat, env,
      String.reduceEq, ite_true, ite_false] at h
    norm_num [complex_sqrt_one] at h
    have hT := h.1.1.2.1.2.2
    change (1 + ComplexFunctions.sqrt 7 * (ComplexFunctions.sqrt 3)⁻¹) ∈ Complex.slitPlane ∧
      (1 - ComplexFunctions.sqrt 7 * (ComplexFunctions.sqrt 3)⁻¹) ∈ Complex.slitPlane at hT
    have h7 : ComplexFunctions.sqrt 7 = (Real.sqrt 7 : ℂ) := complex_sqrt_ofReal (by norm_num : (0 : ℝ) ≤ 7)
    have hlt : Real.sqrt 3 < Real.sqrt 7 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hnot : ¬(1 - Real.sqrt 7 / Real.sqrt 3 > 0) := by
      have hgt : 1 < Real.sqrt 7 / Real.sqrt 3 := (lt_div_iff₀ hpos).2 (by simpa using hlt)
      linarith
    have hs := hT.2
    rw [h7, complex_sqrt_three, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub] at hs
    exact hnot (by simpa only [Complex.mem_slitPlane_iff, Complex.ofReal_re, Complex.ofReal_im, ne_eq, not_true_eq_false, or_false, div_eq_mul_inv] using hs)
/-- Keep the printed expression, ask for values of the printed cube root and square root, and leave out the cuts of the inverse tangents. -/
def rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm with
  id := rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.conditions ++ [.defined (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))),
    .defined (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))]
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.var "a") (.int 2))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.var "a") (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))) (.int 2)))]
  description := "Antiderivative with the square root of a cubic binomial, off the cuts of its inverse tangents" }

def rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, hc, ⟨-, -, hm2⟩, -, d0, -, ⟨a0, hk⟩, n6, hR⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hcs : env "a" ∈ Complex.slitPlane := .inl hm2
  obtain ⟨hc', hr, r0, hR⟩ := cubic_square_root_twenty_ratio a0 d0 hc hR
  have hκ : ((env "b" * (env "a")⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * env "a" = env "b" := cube_root_quotient_cubed_mul hk
  have κ0 : (env "b" * (env "a")⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hk))
  have hs : ComplexFunctions.sqrt (env "a") ^ 2 = 1 * env "a" := by rw [complex_sqrt_sq]; ring
  have q0 : ComplexFunctions.sqrt 2 ≠ 0 := fun h => two_ne_zero ((complex_sqrt_eq_zero _).1 h)
  have p0 : ComplexFunctions.sqrt ((env "b" * env "c" + -1 * 10 * env "a" * env "d") * (6 * env "a" * env "d")⁻¹) ≠ 0 := fun h => r0 ((complex_sqrt_eq_zero _).1 h)
  have s0 : ComplexFunctions.sqrt (env "a") ≠ 0 := fun h => Complex.slitPlane_ne_zero hcs ((complex_sqrt_eq_zero _).1 h)
  obtain ⟨V1, V2, V3, V4⟩ := cubic_square_root_twenty_varies (ε := 1) (t := t) (by norm_num) (complex_sqrt_sq _) hr (complex_sqrt_sq 2) hs hκ a0 κ0
    (hF.mono fun v hv => hv.1.resolve_right fun h => hv.2 (by simp [h, (complex_sqrt_eq_zero _).2]))
  rcases he with rfl | rfl | rfl | rfl
  on_goal 1 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, complex_cpow_three_halves, mul_assoc] using V1⟩
  on_goal 2 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, complex_cpow_three_halves, mul_assoc] using V2⟩
  on_goal 3 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, complex_cpow_three_halves, mul_assoc] using V3⟩
  on_goal 4 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, complex_cpow_three_halves, mul_assoc] using V4⟩
  all_goals
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := right_ne_zero_of_mul hu.2
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [complex_cpow_three_halves, pow_eq_zero_iff (three_ne_zero), hcs, a0, n6, hk, hR, p0, q0, s0, w0, hu.1, mul_eq_zero, not_false_eq_true, true_or, true_and, or_self]

/-- Instance: `a = b = d = 1`, `c = 10 + 6√3`, at `x = 1`. -/
theorem rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨-, hc, ⟨-, -, hm2⟩, -, d0, -, ⟨a0, hk⟩, n6, hR⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hcs : env "a" ∈ Complex.slitPlane := .inl hm2
  obtain ⟨hc', hr, r0, hR⟩ := cubic_square_root_twenty_ratio a0 d0 hc hR
  have hκ : ((env "b" * (env "a")⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * env "a" = env "b" := cube_root_quotient_cubed_mul hk
  have κ0 : (env "b" * (env "a")⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hk))
  have hs : ComplexFunctions.sqrt (env "a") ^ 2 = 1 * env "a" := by rw [complex_sqrt_sq]; ring
  have q0 : ComplexFunctions.sqrt 2 ≠ 0 := fun h => two_ne_zero ((complex_sqrt_eq_zero _).1 h)
  have p0 : ComplexFunctions.sqrt ((env "b" * env "c" + -1 * 10 * env "a" * env "d") * (6 * env "a" * env "d")⁻¹) ≠ 0 := fun h => r0 ((complex_sqrt_eq_zero _).1 h)
  have s0 : ComplexFunctions.sqrt (env "a") ≠ 0 := fun h => Complex.slitPlane_ne_zero hcs ((complex_sqrt_eq_zero _).1 h)
  refine ⟨hC.mono fun v ⟨⟨h, h1⟩, ⟨h', h2⟩, ⟨_, h3⟩, _, h4⟩ => ?_, ?_⟩
  · have w0 := right_ne_zero_of_mul h'.2.2
    simp only [complex_cpow_three_halves] at h1
    simp only [complex_cpow_three_halves, pow_eq_zero_iff (three_ne_zero), hcs, a0, d0, n6, hk, hR, p0, q0, s0, OfNat.ofNat_ne_zero, w0, h.1.2, h1, h2, h3, h4, fd _ h3, fd _ h4, mul_eq_zero,
      not_false_eq_true, true_or, true_and, and_true, or_self]
  · obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩, -, h4⟩ := hC.self_of_nhds
    have hu := hF.self_of_nhds
    simp only [complex_cpow_three_halves] at h1 ⊢
    have D := hasDerivAt_principal_cubic_square_root_twenty (ε := 1) (c := env "c") hasDerivAt_complex_arctan_one_add_one_mul_sq (by simpa using hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq) (by norm_num) (complex_sqrt_sq _) hr
      (complex_sqrt_sq 2) hs hκ a0 d0 hc' (hu.1.resolve_right fun h => hu.2 (by simp [h, (complex_sqrt_eq_zero _).2]))
      (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)
    refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
    ring_nf

open OSR.Calculus in
/-- `rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.withConstantsOffCut with id := "integration.rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut" }

/-- The heads of `rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut`. -/
noncomputable def rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads

theorem rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads]) rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts

/-- The antiderivative with real logarithms where `(b c - 10 a d)/(6 a d)`, a square root of 3, is positive. -/
def rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormPositiveRatioRealLogarithmsCorrected : CalculusRule := { rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm with
  id := rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.id ++ "PositiveRatioRealLogarithmsCorrected"
  conditions := rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.conditions ++ [.gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 0)]
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.var "a") (.int 2))) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.int 3))) (.int (-1))))) (.pow (.app2 .mul (.int 3) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.int 3))) (.int (-1)))) (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.int 3))) (.int (-1))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.app2 .mul (.int 4) (.app1 .ln (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app1 .ln (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app1 .ln (.app2 .add (.app2 .add (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")) (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.app2 .add (.int 4) (.app2 .mul (.int 2) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))))))) (.pow (.app2 .mul (.int 12) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.int (-1))))))
  description := "Antiderivative with real logarithms for (b c - 10 a d)/(6 a d) > 0" }

def rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormPositiveRatioRealLogarithmsCorrected.heads : List HeadSemantics := []

/-- Instance: `a = b = d = 1`, `c = 10 + 6√3`, at `x = 1`. -/
theorem rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormPositiveRatioRealLogarithmsCorrected_holds_real : rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormPositiveRatioRealLogarithmsCorrected.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormPositiveRatioRealLogarithmsCorrected.heads .real := .of_off_all_cuts_real <|
  cubic_square_root_twenty_positive_positive_ratio_logarithms_hold_real rfl rfl rfl rfl rfl rfl rfl

/-- The antiderivative with real logarithms where `(b c - 10 a d)/(6 a d)`, a square root of 3, is negative. -/
def rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormNegativeRatioRealLogarithmsCorrected : CalculusRule := { rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm with
  id := rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.id ++ "NegativeRatioRealLogarithmsCorrected"
  conditions := rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.conditions ++ [.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))]
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.var "a") (.int 2))) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.int 3))) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.int 3))) (.int (-1)))))) (.int (-1)))))))) (.pow (.app2 .mul (.int 3) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.int 3))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.int (-1)))))) (.int (-1))))))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.int 3))) (.int (-1)))))) (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .mul (.int 6) (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2))) (.int (-1))))) (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.var "a") (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .mul (.int 3) (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2))) (.int (-1))))))
  description := "Antiderivative with real logarithms for (b c - 10 a d)/(6 a d) < 0" }

def rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormNegativeRatioRealLogarithmsCorrected.heads : List HeadSemantics := []

/-- Instance: `a = b = d = 1`, `c = 10 - 6√3`, at `x = 1`. -/
theorem rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormNegativeRatioRealLogarithmsCorrected_holds_real : rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormNegativeRatioRealLogarithmsCorrected.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormNegativeRatioRealLogarithmsCorrected.heads .real := .of_off_all_cuts_real <|
  cubic_square_root_twenty_positive_negative_ratio_logarithms_hold_real rfl rfl rfl rfl rfl rfl rfl

/-- 1.1.3.4 #81 fails over ℝ at `a = b = d = 1`, `c = 10 - 6√3` and `x = 0`: the integrand is defined there, and the printed square root of
`(b c - 10 a d)/(6 a d) = -√3` has no value. -/
theorem rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_not_holds_real : ¬rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, -⟩ := root_quadratic_readings_real
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "c" then (10 - 6 * √3) else 1) 0 ?_ ?_ fun h => ?_
  · dsimp only [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, toInt, lt, p3, Real.rpow_neg_one, Real.rpow_ofNat, Real.rpow_natCast, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, one_mul, true_or, true_and, and_true]
    have k (m : ℝ) (hm : m ^ 2 ≠ 108) : m - 6 * √3 ≠ 0 := fun h => hm (by rw [sub_eq_zero.1 h, mul_pow, h3]; norm_num)
    refine ⟨fun h => k (9) (by norm_num) (by linear_combination (1) * h), by linear_combination 36 * h3, by norm_num, k 10 (by norm_num), by norm_num, by norm_num⟩
  · dsimp only [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, lt, p3, Real.rpow_neg_one, Real.rpow_ofNat, Real.rpow_natCast, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      or_iff_of_two_thirds_not_int, one_mul, true_or, true_and, and_true, or_self]
    have k (m : ℝ) (hm : m ^ 2 ≠ 108) : m - 6 * √3 ≠ 0 := fun h => hm (by rw [sub_eq_zero.1 h, mul_pow, h3]; norm_num)
    have c1 : ContinuousAt (fun v : ℝ => 1 + v ^ 3) 0 := by fun_prop
    have c2 : ContinuousAt (fun v : ℝ => 10 - 6 * √3 + v ^ 3) 0 := by fun_prop
    filter_upwards [c1.eventually (lt_mem_nhds (a := 0) (by norm_num)), c2.eventually_ne (show (10 - 6 * √3 + 0 ^ 3 : ℝ) ≠ 0 from fun h => k 10 (by norm_num) (by linear_combination h))] with v h1 h2
    exact ⟨(real_root_defined_two _).2 h1.le, mul_ne_zero h2 (Real.sqrt_ne_zero'.2 h1)⟩
  · dsimp only [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm] at h
    read_rule at h
    replace h := h.1.1.1.1.2.1.2.1.2.2.2
    simp only [pr, toInt, Real.rpow_neg_one, intValue?_eq_some_iff] at h
    replace h := h.resolve_left fun ⟨m, e, _⟩ => three_half_ne_int m e
    have e : (1 * (10 - 6 * √3) + -1 * 10 * 1 * 1) * (6 * 1 * 1)⁻¹ = -√3 := by ring
    rw [e] at h
    have p : 0 < √3 := by positivity
    exact h.elim (fun h => by linarith) fun ⟨_, m, k⟩ => three_half_ne_int m k

/-- 1.1.3.4 #81 fails over ℂ at `a = b = d = 1`, `c = 10 - 6√3` and `x = 0`: the integrand is defined there, and the printed square root of
`(b c - 10 a d)/(6 a d) = -√3` has no value. -/
theorem rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_not_holds_off_all_cuts : ¬rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.HoldsOffAllCuts .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "c" then (10 - 6 * ((√3 : ℝ) : ℂ)) else 1) 0 ?_ ?_ fun h => ?_
  · dsimp only [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, one_mul, true_or, true_and, and_true]
    have k (m : ℂ) (hm : m ^ 2 ≠ 108) : m - 6 * ((√3 : ℝ) : ℂ) ≠ 0 := fun h => hm (by rw [sub_eq_zero.1 h, mul_pow, h3]; norm_num)
    refine ⟨fun h => k (9) (by norm_num) (by linear_combination (1) * h), by linear_combination 36 * h3, by norm_num, k 10 (by norm_num), by norm_num, by norm_num⟩
  · dsimp only [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, one_mul, true_or, true_and, and_true, or_self]
    have k (m : ℂ) (hm : m ^ 2 ≠ 108) : m - 6 * ((√3 : ℝ) : ℂ) ≠ 0 := fun h => hm (by rw [sub_eq_zero.1 h, mul_pow, h3]; norm_num)
    have c1 : ContinuousAt (fun v : ℂ => 1 + v ^ 3) 0 := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 10 - 6 * ((√3 : ℝ) : ℂ) + v ^ 3) 0 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])),
      c2.eventually_ne (show (10 - 6 * ((√3 : ℝ) : ℂ) + 0 ^ 3 : ℂ) ≠ 0 from fun h => k 10 (by norm_num) (by linear_combination h))] with v h1 h2
    exact ⟨.inl h1, mul_ne_zero h2 (fun h => Complex.slitPlane_ne_zero h1 ((complex_sqrt_eq_zero _).1 h))⟩
  · dsimp only [rubi01_01_03_04Rule049XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm] at h
    read_rule at h
    replace h := h.1.1.1.1.2.1.2.1.2.2.2
    simp only [pr, toInt, Complex.cpow_neg_one, complexWithHeads_powDefined_three_halves_iff, intValue?_eq_some_iff] at h
    replace h := h.resolve_left fun ⟨m, e, _⟩ => three_half_ne_int m e
    have e : (1 * (10 - 6 * ((√3 : ℝ) : ℂ)) + -1 * 10 * 1 * 1) * (6 * 1 * 1)⁻¹ = ((-√3 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.ofReal_mem_slitPlane] at h
    linarith [Real.sqrt_nonneg 3]

/-- Keep the printed expression, ask for values of the printed cube root and square root, and leave out the cuts of the inverse tangents. -/
def rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm with
  id := rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.conditions ++ [.defined (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))),
    .defined (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))]
  offCutComplex := [.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 10)) (.var "a")) (.var "d"))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))) (.int 2))]
  description := "Antiderivative with the square root of a cubic binomial, off the cuts of its inverse tangents" }

def rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, hc, ⟨-, -, hm2⟩, -, d0, -, ⟨a0, hk⟩, n6, hR⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hcs : -1 * env "a" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, Complex.neg_re]; linarith)
  obtain ⟨hc', hr, r0, hR⟩ := cubic_square_root_twenty_ratio a0 d0 hc hR
  have hκ : ((env "b" * (env "a")⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * env "a" = env "b" := cube_root_quotient_cubed_mul hk
  have κ0 : (env "b" * (env "a")⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hk))
  have hs : ComplexFunctions.sqrt (-1 * env "a") ^ 2 = -1 * env "a" := by rw [complex_sqrt_sq]
  have q0 : ComplexFunctions.sqrt 2 ≠ 0 := fun h => two_ne_zero ((complex_sqrt_eq_zero _).1 h)
  have p0 : ComplexFunctions.sqrt ((env "b" * env "c" + -1 * 10 * env "a" * env "d") * (6 * env "a" * env "d")⁻¹) ≠ 0 := fun h => r0 ((complex_sqrt_eq_zero _).1 h)
  have s0 : ComplexFunctions.sqrt (-1 * env "a") ≠ 0 := fun h => Complex.slitPlane_ne_zero hcs ((complex_sqrt_eq_zero _).1 h)
  obtain ⟨V1, V2, V3, V4⟩ := cubic_square_root_twenty_varies (ε := -1) (t := t) (by norm_num) (complex_sqrt_sq _) hr (complex_sqrt_sq 2) hs hκ a0 κ0
    (hF.mono fun v hv => hv.1.resolve_right fun h => hv.2 (by simp [h, (complex_sqrt_eq_zero _).2]))
  rcases he with rfl | rfl | rfl | rfl
  on_goal 1 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, complex_cpow_three_halves, mul_assoc] using V1⟩
  on_goal 2 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, complex_cpow_three_halves, mul_assoc] using V2⟩
  on_goal 3 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, complex_cpow_three_halves, mul_assoc] using V3⟩
  on_goal 4 => refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, complex_cpow_three_halves, mul_assoc] using V4⟩
  all_goals
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := right_ne_zero_of_mul hu.2
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [complex_cpow_three_halves, pow_eq_zero_iff (three_ne_zero), hcs, a0, n6, hk, hR, p0, q0, s0, w0, hu.1, mul_eq_zero, not_false_eq_true, true_or, true_and, or_self]

/-- Instance: `a = b = -1`, `d = 1`, `c = 10 + 6√3`, at `x = 1 + i`. -/
theorem rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨-, hc, ⟨-, -, hm2⟩, -, d0, -, ⟨a0, hk⟩, n6, hR⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hcs : -1 * env "a" ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, Complex.neg_re]; linarith)
  obtain ⟨hc', hr, r0, hR⟩ := cubic_square_root_twenty_ratio a0 d0 hc hR
  have hκ : ((env "b" * (env "a")⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * env "a" = env "b" := cube_root_quotient_cubed_mul hk
  have κ0 : (env "b" * (env "a")⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hk))
  have hs : ComplexFunctions.sqrt (-1 * env "a") ^ 2 = -1 * env "a" := by rw [complex_sqrt_sq]
  have q0 : ComplexFunctions.sqrt 2 ≠ 0 := fun h => two_ne_zero ((complex_sqrt_eq_zero _).1 h)
  have p0 : ComplexFunctions.sqrt ((env "b" * env "c" + -1 * 10 * env "a" * env "d") * (6 * env "a" * env "d")⁻¹) ≠ 0 := fun h => r0 ((complex_sqrt_eq_zero _).1 h)
  have s0 : ComplexFunctions.sqrt (-1 * env "a") ≠ 0 := fun h => Complex.slitPlane_ne_zero hcs ((complex_sqrt_eq_zero _).1 h)
  refine ⟨hC.mono fun v ⟨⟨h, h1⟩, ⟨h', h2⟩, ⟨_, h3⟩, _, h4⟩ => ?_, ?_⟩
  · have w0 := right_ne_zero_of_mul h'.2.2
    simp only [complex_cpow_three_halves] at h1
    simp only [complex_cpow_three_halves, pow_eq_zero_iff (three_ne_zero), hcs, a0, d0, n6, hk, hR, p0, q0, s0, OfNat.ofNat_ne_zero, w0, h.1.2, h1, h2, h3, h4, fd _ h1, fd _ h2, mul_eq_zero,
      not_false_eq_true, true_or, true_and, and_true, or_self]
  · obtain ⟨⟨-, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩, -, h4⟩ := hC.self_of_nhds
    have hu := hF.self_of_nhds
    simp only [complex_cpow_three_halves] at h1 ⊢
    have D := hasDerivAt_principal_cubic_square_root_twenty (ε := -1) (c := env "c") hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq (by simpa using hasDerivAt_complex_arctan_one_add_one_mul_sq) (by norm_num) (complex_sqrt_sq _) hr
      (complex_sqrt_sq 2) hs hκ a0 d0 hc' (hu.1.resolve_right fun h => hu.2 (by simp [h, (complex_sqrt_eq_zero _).2]))
      (by simpa using h1) (by simpa using h2) (by simpa using h3) (by simpa using h4)
    refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
    ring_nf

open OSR.Calculus in
/-- `rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.withConstantsOffCut with id := "integration.rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut" }

/-- The heads of `rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut`. -/
noncomputable def rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads

theorem rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads]) rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts

/-- The antiderivative with real logarithms where `(b c - 10 a d)/(6 a d)`, a square root of 3, is positive. -/
def rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormPositiveRatioRealLogarithmsCorrected : CalculusRule := { rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm with
  id := rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.id ++ "PositiveRatioRealLogarithmsCorrected"
  conditions := rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.conditions ++ [.gt (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 0)]
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2))) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.int 3))) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.int 3))) (.int (-1)))))) (.int (-1)))))))) (.pow (.app2 .mul (.int 3) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.int (-1)))))) (.int (-1))))))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.int 3))) (.int (-1))))) (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .mul (.int 6) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.int (-1))))) (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .mul (.int 3) (.app2 .root (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))) (.int 2))) (.int (-1))))))
  description := "Antiderivative with real logarithms for (b c - 10 a d)/(6 a d) > 0" }

def rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormPositiveRatioRealLogarithmsCorrected.heads : List HeadSemantics := []

/-- Instance: `a = b = -1`, `d = 1`, `c = 10 + 6√3`, at `x = -2`. -/
theorem rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormPositiveRatioRealLogarithmsCorrected_holds_real : rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormPositiveRatioRealLogarithmsCorrected.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormPositiveRatioRealLogarithmsCorrected.heads .real := .of_off_all_cuts_real <|
  cubic_square_root_twenty_negative_positive_ratio_logarithms_hold_real rfl rfl rfl rfl rfl rfl rfl

/-- The antiderivative with real logarithms where `(b c - 10 a d)/(6 a d)`, a square root of 3, is negative. -/
def rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormNegativeRatioRealLogarithmsCorrected : CalculusRule := { rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm with
  id := rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.id ++ "NegativeRatioRealLogarithmsCorrected"
  conditions := rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.conditions ++ [.gt (.int 0) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))]
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1))))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2))) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.int 3))) (.int (-1))))) (.pow (.app2 .mul (.int 3) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.int 3))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.int 3))) (.int (-1)))))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.app2 .mul (.int 4) (.app1 .ln (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.app2 .mul (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2)) (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app1 .ln (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "a")) (.int 2)) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1)))))) (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2))) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")))))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 2) (.app1 .ln (.app2 .add (.app2 .add (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x")) (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.pow (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))) (.var "x"))))) (.app2 .add (.int 4) (.app2 .mul (.int 2) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))))))))) (.pow (.app2 .mul (.int 12) (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 10) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.app2 .mul (.int 6) (.var "a")) (.var "d")) (.int (-1))))) (.int 2))) (.int (-1))))))
  description := "Antiderivative with real logarithms for (b c - 10 a d)/(6 a d) < 0" }

def rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormNegativeRatioRealLogarithmsCorrected.heads : List HeadSemantics := []

/-- Instance: `a = b = -1`, `d = 1`, `c = 10 - 6√3`, at `x = -2`. -/
theorem rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormNegativeRatioRealLogarithmsCorrected_holds_real : rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormNegativeRatioRealLogarithmsCorrected.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedFormNegativeRatioRealLogarithmsCorrected.heads .real := .of_off_all_cuts_real <|
  cubic_square_root_twenty_negative_negative_ratio_logarithms_hold_real rfl rfl rfl rfl rfl rfl rfl

/-- 1.1.3.4 #82 fails over ℝ at `a = b = -1`, `d = 1`, `c = 10 - 6√3` and `x = -2`: the integrand is defined there, and the printed square root
of `(b c - 10 a d)/(6 a d) = -√3` has no value. -/
theorem rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_not_holds_real : ¬rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, -⟩ := root_quadratic_readings_real
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "a" then (-1) else if s = "b" then -1 else if s = "c" then 10 - 6 * √3 else 1) (-2) ?_ ?_ fun h => ?_
  · dsimp only [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, toInt, lt, p3, Real.rpow_neg_one, Real.rpow_ofNat, Real.rpow_natCast, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, one_mul, true_or, true_and, and_true]
    have k (m : ℝ) (hm : m ^ 2 ≠ 108) : m - 6 * √3 ≠ 0 := fun h => hm (by rw [sub_eq_zero.1 h, mul_pow, h3]; norm_num)
    refine ⟨fun h => k (9) (by norm_num) (by linear_combination (-1) * h), by linear_combination 36 * h3, by norm_num, k 10 (by norm_num), by norm_num, by norm_num⟩
  · dsimp only [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, lt, p3, Real.rpow_neg_one, Real.rpow_ofNat, Real.rpow_natCast, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      or_iff_of_two_thirds_not_int, one_mul, true_or, true_and, and_true, or_self]
    have k (m : ℝ) (hm : m ^ 2 ≠ 108) : m - 6 * √3 ≠ 0 := fun h => hm (by rw [sub_eq_zero.1 h, mul_pow, h3]; norm_num)
    have c1 : ContinuousAt (fun v : ℝ => -1 + -1 * v ^ 3) (-2) := by fun_prop
    have c2 : ContinuousAt (fun v : ℝ => 10 - 6 * √3 + v ^ 3) (-2) := by fun_prop
    filter_upwards [c1.eventually (lt_mem_nhds (a := 0) (by norm_num)), c2.eventually_ne (show (10 - 6 * √3 + (-2) ^ 3 : ℝ) ≠ 0 from fun h => k 2 (by norm_num) (by linear_combination h))] with v h1 h2
    exact ⟨(real_root_defined_two _).2 h1.le, mul_ne_zero h2 (Real.sqrt_ne_zero'.2 h1)⟩
  · dsimp only [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm] at h
    read_rule at h
    replace h := h.1.1.1.1.2.1.2.1.2.2.2
    simp only [pr, toInt, Real.rpow_neg_one, intValue?_eq_some_iff] at h
    replace h := h.resolve_left fun ⟨m, e, _⟩ => three_half_ne_int m e
    have e : (-1 * (10 - 6 * √3) + -1 * 10 * -1 * 1) * (6 * -1 * 1)⁻¹ = -√3 := by ring
    rw [e] at h
    have p : 0 < √3 := by positivity
    exact h.elim (fun h => by linarith) fun ⟨_, m, k⟩ => three_half_ne_int m k

/-- 1.1.3.4 #82 fails over ℂ at `a = b = -1`, `d = 1`, `c = 10 - 6√3` and `x = -2`: the integrand is defined there, and the printed square root
of `(b c - 10 a d)/(6 a d) = -√3` has no value. -/
theorem rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm_not_holds_off_all_cuts : ¬rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm.HoldsOffAllCuts .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "a" then (-1) else if s = "b" then -1 else if s = "c" then 10 - 6 * ((√3 : ℝ) : ℂ) else 1) (-2) ?_ ?_ fun h => ?_
  · dsimp only [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, one_mul, true_or, true_and, and_true]
    have k (m : ℂ) (hm : m ^ 2 ≠ 108) : m - 6 * ((√3 : ℝ) : ℂ) ≠ 0 := fun h => hm (by rw [sub_eq_zero.1 h, mul_pow, h3]; norm_num)
    refine ⟨fun h => k (9) (by norm_num) (by linear_combination (-1) * h), by linear_combination 36 * h3, by norm_num, k 10 (by norm_num), by norm_num, by norm_num⟩
  · dsimp only [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, one_mul, true_or, true_and, and_true, or_self]
    have k (m : ℂ) (hm : m ^ 2 ≠ 108) : m - 6 * ((√3 : ℝ) : ℂ) ≠ 0 := fun h => hm (by rw [sub_eq_zero.1 h, mul_pow, h3]; norm_num)
    have c1 : ContinuousAt (fun v : ℂ => -1 + -1 * v ^ 3) (-2) := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 10 - 6 * ((√3 : ℝ) : ℂ) + v ^ 3) (-2) := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])),
      c2.eventually_ne (show (10 - 6 * ((√3 : ℝ) : ℂ) + (-2) ^ 3 : ℂ) ≠ 0 from fun h => k 2 (by norm_num) (by linear_combination h))] with v h1 h2
    exact ⟨.inl h1, mul_ne_zero h2 (fun h => Complex.slitPlane_ne_zero h1 ((complex_sqrt_eq_zero _).1 h))⟩
  · dsimp only [rubi01_01_03_04Rule050XOverProductOfCubicBinomialAndSqrtCubicBinomialClosedForm] at h
    read_rule at h
    replace h := h.1.1.1.1.2.1.2.1.2.2.2
    simp only [pr, toInt, Complex.cpow_neg_one, complexWithHeads_powDefined_three_halves_iff, intValue?_eq_some_iff] at h
    replace h := h.resolve_left fun ⟨m, e, _⟩ => three_half_ne_int m e
    have e : (-1 * (10 - 6 * ((√3 : ℝ) : ℂ)) + -1 * 10 * -1 * 1) * (6 * -1 * 1)⁻¹ = ((-√3 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.ofReal_mem_slitPlane] at h
    linarith [Real.sqrt_nonneg 3]

/-- Keep the printed expression, ask for a value of the printed cube root, and leave out the cuts of the logarithms and the inverse tangent. -/
def rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm with
  id := rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm.conditions ++ [.defined (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))]
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.int 2)),
    (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))),
    (.app2 .add (.app2 .mul (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "c") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.var "x")) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))]
  description := "Antiderivative with the two-thirds power of a cubic binomial, off the cuts of its logarithms and inverse tangent" }

def rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, a0, -, c0, d0, -, hk⟩ := hc
  have hq : (((env "b" * env "c" + -1 * env "a" * env "d") * (env "c")⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * env "c" = env "b" * env "c" - env "a" * env "d" := by rw [cube_root_quotient_cubed_mul hk]; ring
  have q0 : ((env "b" * env "c" + -1 * env "a" * env "d") * (env "c")⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hk))
  have r0 := complex_sqrt_three_ne_zero
  obtain ⟨V1, V2, V3⟩ := cubic_binomial_two_thirds_varies (c := env "c") (t := t) complex_sqrt_three_sq q0 a0 d0 (hF.mono fun v hv => hv.1)
  rcases he with rfl | rfl | rfl
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc] using V1⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_cubic_binomial hu.1).2.1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [c0, hk, r0, w0, hu.1, not_false_eq_true, true_or, true_and, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc] using V2⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, mul_assoc] using V3⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_cube_root_of_cubic_binomial hu.1).2.1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [c0, hk, r0, w0, hu.1, not_false_eq_true, true_or, true_and, or_self]

/-- Instance: `a = c = d = 1`, `b = 2`, at `x = 1 + i`. -/
theorem rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  have ln : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).ln u = Complex.log u := fun _ => rfl
  have ld : ∀ u : ℂ, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u ↔ u ≠ 0 := fun _ => .rfl
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_ofNat, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_three_iff, exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, complexWithHeads_powDefined_three_halves_iff, three_halves_int_or_iff, sq, sr, ac, ad, fa, ln, ld, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨-, a0, -, c0, d0, -, hk⟩ := hc
  have hq : (((env "b" * env "c" + -1 * env "a" * env "d") * (env "c")⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * env "c" = env "b" * env "c" - env "a" * env "d" := by rw [cube_root_quotient_cubed_mul hk]; ring
  have q0 : ((env "b" * env "c" + -1 * env "a" * env "d") * (env "c")⁻¹) ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hk))
  have r0 := complex_sqrt_three_ne_zero
  refine ⟨hC.mono fun v ⟨⟨h, h1⟩, h2, _, h3⟩ => ?_, ?_⟩
  · simp only [pow_eq_zero_iff two_ne_zero, c0, hk, r0, q0, OfNat.ofNat_ne_zero, h.1.2.1, h.1.2.2, h1, Complex.slitPlane_ne_zero h2, Complex.slitPlane_ne_zero h3, ne_eq, mul_eq_zero,
      not_false_eq_true, true_and, and_true, or_self]
  · obtain ⟨⟨h, h1⟩, h2, -, h3⟩ := hC.self_of_nhds
    simp only [cpow_two_thirds]
    exact hasDerivAt_complex_cubic_binomial_two_thirds h.1.2.1 complex_sqrt_three_sq hq q0 a0 c0 h1 h2 h3

/-- 1.1.3.4 #84 fails over ℂ at `a = 2`, `b = c = d = 1` and `x = 0`: the integrand is defined there, and the printed `((b c - a d)/c)^(1/3)` is
`(-1)^(1/3)`, on the branch cut. -/
theorem rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm_not_holds_off_all_cuts : ¬rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm.HoldsOffAllCuts .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have h3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "a" then 2 else 1) 0 ?_ ?_ fun h => ?_
  · dsimp only [rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff, one_mul, true_or, true_and, and_true]
    norm_num
  · dsimp only [rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, lt, sq, sr, Complex.cpow_neg_one, Complex.cpow_ofNat, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, exists_int_eq_three_iff,
      or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_two_thirds_iff, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => 2 + v ^ 3) 0 := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => 1 + v ^ 3) 0 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])),
      c2.eventually_ne (show (1 + 0 ^ 3 : ℂ) ≠ 0 from by norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩
  · dsimp only [rubi01_01_03_04Rule052XOverProductOfCubicBinomialToTwoThirdsAndCubicBinomialClosedForm] at h
    read_rule at h
    replace h := h.1.1.1.1.1.1.2.2
    simp only [pr, toInt, Complex.cpow_neg_one, complexWithHeads_powDefined_third_iff, intValue?_eq_some_iff, inv_three_int_or_iff] at h
    norm_num [Complex.slitPlane] at h

end OSR.Rubi
