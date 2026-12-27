module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.SampleValues

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.2.3.3 #67 fails over `ℝ` at `a = -3`, `c = -3`, `d = -3`, `e = -3`, `n = 2`, `n2 = 4`, with
`1` for every other parameter: the integrand is defined near `x = 1`, and the result is not
defined at `x = 1`. -/
theorem rubi01_02_03_03Rule025BinomialOverTrinomialExpansion_not_holds_real : ¬rubi01_02_03_03Rule025BinomialOverTrinomialExpansion.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_02_03_03Rule025BinomialOverTrinomialExpansion h (by simp [rubi01_02_03_03Rule025BinomialOverTrinomialExpansion, List.lookup])
    (fun s => if s = "a" ∨ s = "c" ∨ s = "d" ∨ s = "e" then -3 else if s = "n" then 2 else if s =
      "n2" then 4 else 1)
    (by real_defined [rubi01_02_03_03Rule025BinomialOverTrinomialExpansion])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_02_03_03Rule025BinomialOverTrinomialExpansion, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rubi01_02_03_03Rule025BinomialOverTrinomialExpansion] at hΦ

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.2.3.3 #65, with 2 d e^(-1) - b c^(-1) ≥ 0. -/
def rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.pow (.var "x") (.var "n"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.pow (.var "x") (.var "n"))) (.int (-1)))))]
  independent := ["d", "e", "n", "a", "b", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.int 0),
    .or (.gt (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 0)) (.ge (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 0)),
    .or (.gt (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 0)) (.eq (.var "d") (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.int 2)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 0)]
  priority := 202761
  description := "RUBI 1.2.3.3 #65"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:65" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#65"

theorem rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate.conditions rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate.body rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate.result rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, hq1, ⟨k1, hi1⟩, Hg1, -, -, H2, H3, H4, H5, H6, H7, ⟨H8, H9⟩, Hg2⟩ := hc
  obtain rfl : n = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : c = a * e ^ 2 / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (4 * k1) = (x ^ k1) ^ 4 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 4 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (2 * (k1 : 𝕜))) (r := (x ^ k1) ^ 4) (4
      * k1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (hz2)
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)
      * 2⁻¹) (r := x ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2] at H13 ⊢
  have hq_1 : (a * e ^ 2) * I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 ^ 2 = 2 * a
      * d * e - b * d ^ 2 := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)]; field_simp; ring
  have hn2 : (x ^ k1) ^ 4 * a * e ^ 2 + (x ^ k1) ^ 2 * b * d ^ 2 + a * d ^ 2 ≠ 0 := fun h => H13 (by
    rw [show a + b * (x ^ k1) ^ 2 + a * e ^ 2 / d ^ 2 * (x ^ k1) ^ 4 = ((x ^ k1) ^ 4 * a
        * e ^ 2 + (x ^ k1) ^ 2 * b * d ^ 2 + a * d ^ 2)
        * (1 / d ^ 2) by (generalize x ^ k1 = X1 at *; field_simp; ring), h, zero_mul])
  have hn3 : e ^ 2 * ((x ^ k1) ^ 4 * a * e ^ 2 + (x ^ k1) ^ 2 * b * d ^ 2 + a * d ^ 2) ≠ 0 := by
    rw [show e ^ 2 * ((x ^ k1) ^ 4 * a * e ^ 2 + (x ^ k1) ^ 2 * b * d ^ 2 + a * d ^ 2) = e ^ 2
        * ((x ^ k1) ^ 4 * a * e ^ 2 + (x ^ k1) ^ 2 * b * d ^ 2 + a * d ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero _ H3) (hn2)
  have hn4 : (x ^ k1) ^ 2 * e + x ^ k1 * e * I.root (2 * d * e⁻¹ + -1 * b * (a
      * e ^ 2 / d ^ 2)⁻¹) 2 + d ≠ 0 := fun h => hn3 (by
    linear_combination (a * e ^ 2 * ((x ^ k1) ^ 2 * e - x ^ k1 * e * I.root (2 * d * e⁻¹ + -1 * b
        * (a * e ^ 2 / d ^ 2)⁻¹) 2 + d)) * h + ((x ^ k1) ^ 2 * e ^ 2) * hq_1)
  have hn5 : d * e⁻¹ + I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2
      * x ^ k1 + (x ^ k1) ^ 2 ≠ 0 := by
    rw [show d * e⁻¹ + I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2
        * x ^ k1 + (x ^ k1) ^ 2 = (((x ^ k1) ^ 2 * e + x ^ k1 * e * I.root (2 * d * e⁻¹ + -1 * b
        * (a * e ^ 2 / d ^ 2)⁻¹) 2 + d)) / (e) by (generalize I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 = X2 at *; generalize x ^ k1 = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn4) (H3)
  have hn6 : (x ^ k1) ^ 2 * e - x ^ k1 * e * I.root (2 * d * e⁻¹ + -1 * b * (a
      * e ^ 2 / d ^ 2)⁻¹) 2 + d ≠ 0 := fun h => hn3 (by
    linear_combination (a * e ^ 2 * ((x ^ k1) ^ 2 * e + x ^ k1 * e * I.root (2 * d * e⁻¹ + -1 * b
        * (a * e ^ 2 / d ^ 2)⁻¹) 2 + d)) * h + ((x ^ k1) ^ 2 * e ^ 2) * hq_1)
  have hn7 : d * e⁻¹ + -1 * I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2
      * x ^ k1 + (x ^ k1) ^ 2 ≠ 0 := by
    rw [show d * e⁻¹ + -1 * I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2
        * x ^ k1 + (x ^ k1) ^ 2 = (((x ^ k1) ^ 2 * e - x ^ k1 * e * I.root (2 * d * e⁻¹ + -1 * b
        * (a * e ^ 2 / d ^ 2)⁻¹) 2 + d)) / (e) by (generalize I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 = X2 at *; generalize x ^ k1 = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn6) (H3)
  refine ⟨⟨⟨⟨⟨H3, ⟨⟨H3, H7⟩, (L.rootDefined_of_nonneg _ Hg2)⟩, hp3.1⟩, hp1.1⟩, hn5⟩, ⟨⟨H3, ⟨⟨H3, H7⟩,
      (L.rootDefined_of_nonneg _ Hg2)⟩, hp3.1⟩, hp1.1⟩, hn7⟩, ⟨mul_ne_zero (by norm_num) (H7),
      mul_ne_zero (by norm_num) (H7)⟩, ?_⟩
  have hx1 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hn8 : 2 * a * e - b * d ≠ 0 := fun h => H1 (by
    rw [show b ^ 2 + -1 * 4 * a * (a * e ^ 2 / d ^ 2) = (2 * a * e - b * d) * (((-1) * 2 * a
        * e - b * d) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hn9 : 2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹ ≠ 0 := by
    rw [show 2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹ = (d * (2 * a * e - b * d)) / (a
        * e ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (H2) (hn8)) (mul_ne_zero (H5) (pow_ne_zero _ H3))
  have hx2 : I.root (2 * d * e⁻¹ + -1 * b * (a
      * e ^ 2 / d ^ 2)⁻¹) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) hn9)
  have hs1 : (a * e ^ 2) * I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 ^ 2 = d * (2
      * a * e - b * d) := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)]; field_simp; ring
  have hn10 : -d ^ 2 ≠ 0 := by
    rw [show -d ^ 2 = (-1) * d ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  have hd1 : -d ^ 2 ≠ 0 := hn10
  generalize x ^ k1 = X1 at *
  generalize I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 = X2 at *
  obtain rfl : b = ((-1) * 2 * a * d * e + a * e ^ 2
      * X2 ^ 2) / -d ^ 2 := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H6).1
  generalize eD1 : d * e⁻¹ + X2 * X1 + X1 ^ 2 = D1 at *
  generalize eD2 : d * e⁻¹ + -1 * X2 * X1 + X1 ^ 2 = D2 at *
  generalize eD3 : a + ((-1) * 2 * a * d * e + a * e ^ 2 * X2 ^ 2) / -d ^ 2 * X1 ^ 2 + a
      * e ^ 2 / d ^ 2 * X1 ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate_holds_real : rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate.HoldsOffAllCuts .complex := rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule024BinomialOverTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule024BinomialOverTrinomialExpansion.conditions rubi01_02_03_03Rule024BinomialOverTrinomialExpansion.body rubi01_02_03_03Rule024BinomialOverTrinomialExpansion.result rubi01_02_03_03Rule024BinomialOverTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule024BinomialOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, hq1, ⟨k1, hi1⟩, Hg1, Hg2, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (4 * k1) = (x ^ k1) ^ 4 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 4 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (2 * (k1 : 𝕜))) (r := (x ^ k1) ^ 4) (4
      * k1) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2] at H11 ⊢
  have hq_1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ^ 2 = (-1) * 4 * a * c + b ^ 2 := by
    rw [L.root_sq _ ((L.root_of_pos _ Hg2).1)]; ring
  have hn1 : (x ^ k1) ^ 4 * c + (x ^ k1) ^ 2 * b + a ≠ 0 := fun h => H11 (by linear_combination h)
  have hn2 : 4 * c * ((x ^ k1) ^ 4 * c + (x ^ k1) ^ 2 * b + a) ≠ 0 := by
    rw [show 4 * c * ((x ^ k1) ^ 4 * c + (x ^ k1) ^ 2 * b + a) = 4 * c * ((x ^ k1) ^ 4
        * c + (x ^ k1) ^ 2 * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)
  have hn3 : 2 * (x ^ k1) ^ 2 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * (x ^ k1) ^ 2 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * hq_1)
  have hn4 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * (x ^ k1) ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * (x ^ k1) ^ 2 = (1 / 2)
        * (2 * (x ^ k1) ^ 2 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hn5 : 2 * (x ^ k1) ^ 2 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * (x ^ k1) ^ 2 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * hq_1)
  have hn6 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * (x ^ k1) ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * (x ^ k1) ^ 2 = (1 / 2) * (2
        * (x ^ k1) ^ 2 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn5)
  have hn7 : 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 = 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero (L.root_of_pos _ Hg2).1 H1))
  refine ⟨⟨⟨⟨(L.root_of_pos _ Hg2).1, hp1.1⟩, hn4⟩, ⟨(L.root_of_pos _ Hg2).1, hp1.1⟩, hn6⟩,
      ⟨⟨(L.root_of_pos _ Hg2).1, hn7⟩, (L.root_of_pos _ Hg2).1, hn7⟩, ?_⟩
  have hx1 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx2 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 H1)
  have hs1 := L.root_sq _ ((L.root_of_pos _ Hg2).1)
  have hn8 : ((-1) * 4 * c) ≠ 0 := by
    rw [show ((-1) * 4 * c) = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H7)
  have hd1 : ((-1) * 4 * c) ≠ 0 := hn8
  generalize x ^ k1 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H5).1
  generalize eD1 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * X1 ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X2 * 2⁻¹ + c * X1 ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * X1 ^ 2 + c * X1 ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_03Rule024BinomialOverTrinomialExpansion_holds_real : rubi01_02_03_03Rule024BinomialOverTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_03Rule024BinomialOverTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule024BinomialOverTrinomialExpansion_holds_complex : rubi01_02_03_03Rule024BinomialOverTrinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule024BinomialOverTrinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
