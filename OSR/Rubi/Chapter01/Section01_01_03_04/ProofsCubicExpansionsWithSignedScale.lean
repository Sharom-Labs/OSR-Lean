module

public import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsCoverageForWrittenCubicExpansion
import OSR.Toolkit.LinearCombinationRoots

@[expose] public section
noncomputable section

/-!
# Cubic-binomial partial fractions with a signed real cube root

The real translation of `Rt[u,3]` as a fractional power can lose the
negative radicands. The same partial fractions work with the signed cube
root `u / ((u²)^(1/3))`: its only divisor cannot vanish because the two
release selectors imply `d/c ≠ 0`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def signedCubeScaleRatio : Expr := .app2 .mul (.var "d") (.pow (.var "c") (.int (-1)))

def signedCubeScale : Expr :=
  .app2 .mul signedCubeScaleRatio (.pow (.pow (.pow signedCubeScaleRatio (.int 2)) (.pow (.int 3) (.int (-1)))) (.int (-1)))

/-- The same partial fractions, using a signed real cube root and only the two written relations. -/
def rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionWithSignedCubeRoot : CalculusRule :=
  {rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten with
    id := "integration.rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionWithSignedCubeRoot"
    legacyId := rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten.legacyId
    result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") signedCubeScale) (.pow (.app2 .mul (.int 4) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow signedCubeScale (.int 2))) (.pow (.app2 .mul (.int 12) (.var "b")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 12) (.var "b")) (.var "c")) (.int (-1)))) (.var "I3")))
    integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.int 8) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 3)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul signedCubeScale (.var "x"))) (.pow (.app2 .mul (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) signedCubeScale) (.var "x"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow signedCubeScale (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) signedCubeScale) (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.int 4) (.app2 .mul (.app2 .mul (.int 2) signedCubeScale) (.var "x"))) (.app2 .mul (.pow signedCubeScale (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.int 2))) (.int (-1)))))] }

private theorem signed_expansion_holds :
    ReductionHoldsForAllExponents .real .real "x" rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionWithSignedCubeRoot.conditions rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionWithSignedCubeRoot.body rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionWithSignedCubeRoot.result rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionWithSignedCubeRoot.integrals := by
  let P := PowerExtension.real
  let L := InterpretationLawsNearPoint.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionWithSignedCubeRoot, rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionAsWritten, rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansion, signedCubeScale, signedCubeScaleRatio, List.take_succ_cons, List.take_zero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hn, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have hbc : b * c ≠ 0 := by
    intro hz
    apply hn
    linear_combination 9 * hz - hq
  have had : a * d ≠ 0 := by
    intro hz
    apply hbc
    have hz' : 8 * (b * c) = 0 := by linear_combination hq - hz
    exact (mul_eq_zero.mp hz').resolve_left (by norm_num)
  have hb := left_ne_zero_of_mul hbc
  have hc0 := right_ne_zero_of_mul hbc
  have hd := right_ne_zero_of_mul had
  have hu : d * c⁻¹ ≠ 0 := mul_ne_zero hd (inv_ne_zero hc0)
  have h3 := L.powDefined_of_pos (p := 3⁻¹) (sq_pos_of_ne_zero hu)
  have ht := L.root_power_pow_eq_self h3 3 (by norm_num)
  have ht0 := L.pow_ne h3
  have hq0 : d * c⁻¹ * (P.pow ((d * c⁻¹) ^ 2) 3⁻¹)⁻¹ ≠ 0 := mul_ne_zero hu (inv_ne_zero ht0)
  have hq3 : (d * c⁻¹ * (P.pow ((d * c⁻¹) ^ 2) 3⁻¹)⁻¹) ^ 3 = d * c⁻¹ := by
    rw [mul_pow, inv_pow, ht]
    field_simp
  have hcert : c ≠ 0 ∧ (c ≠ 0 ∧
      ((∃ n : ℤ, (3 : ℝ)⁻¹ = n ∧ (n < 0 → (d * c⁻¹) ^ 2 ≠ 0)) ∨
        P.powDefined ((d * c⁻¹) ^ 2) 3⁻¹)) ∧ P.pow ((d * c⁻¹) ^ 2) 3⁻¹ ≠ 0 :=
    ⟨hc0, ⟨hc0, Or.inr h3⟩, ht0⟩
  generalize d * c⁻¹ * (P.pow ((d * c⁻¹) ^ 2) 3⁻¹)⁻¹ = q at *
  have h4 := hq3
  have h7 := hq0
  obtain rfl : d = c * q ^ 3 := by rw [h4]; field_simp
  obtain rfl : a = -(8 * b) / q ^ 3 := (eq_div_iff (pow_ne_zero 3 h7)).2 (mul_left_cancel₀ hc0 (by linear_combination hq))
  generalize FieldInterpretation.real.root (c + c * q ^ 3 * x ^ 3) 2 = X at *
  obtain ⟨h8, h9⟩ := mul_ne_zero_iff.1 h2
  have e1 : -(8 * b) / q ^ 3 + b * x ^ 3 =
      -b * ((2 + -1 * q * x) * (4 + 2 * q * x + q ^ 2 * x ^ 2)) / q ^ 3 := by field_simp; ring
  rw [e1] at h8
  have h10 := (div_ne_zero_iff.1 h8).1
  obtain ⟨-, h11⟩ := mul_ne_zero_iff.1 h10
  obtain ⟨h12, h13⟩ := mul_ne_zero_iff.1 h11
  have e2 : 8 * c + -1 * (c * q ^ 3) * x ^ 3 =
      c * ((2 + -1 * q * x) * (4 + 2 * q * x + q ^ 2 * x ^ 2)) := by ring
  have h4b : (4 : ℝ) * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have h12b : (12 : ℝ) * b ≠ 0 := mul_ne_zero (by norm_num) hb
  refine ⟨⟨⟨h1, mul_ne_zero (e2 ▸ mul_ne_zero hc0 h11) h9⟩, ⟨hcert, ⟨hcert,
      h1⟩, mul_ne_zero h12 h9⟩,
    ⟨hcert, hcert⟩, ⟨⟨hcert, hcert⟩, h1⟩,
        mul_ne_zero h13 h9⟩,
    ⟨⟨⟨hcert, h4b⟩, hcert, h12b⟩, mul_ne_zero h12b hc0⟩, ?_⟩
  rw [e1, e2]
  generalize eA : 2 + -1 * q * x = A at *
  generalize eB : 4 + 2 * q * x + q ^ 2 * x ^ 2 = B at *
  field_simp
  subst eA eB
  ring

/-- The signed root works at every real source point of the release rule. -/
theorem rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionWithSignedCubeRoot_holds_real :
    rubi01_01_03_04Rule048XOverProductOfCubicBinomialAndSqrtCubicBinomialExpansionWithSignedCubeRoot.HoldsForAllExponents .real := signed_expansion_holds

end OSR.Rubi
