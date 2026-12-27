module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules066To090WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SampleValues
import OSR.Toolkit.ScaledRootRatio
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.1.2.9 #167 fails over `ℝ` at `a = -1`, `b = 4`, `e = 2`, with `1` for every other parameter:
the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting_not_holds_real :
    ¬rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting h (by simp [rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting, List.lookup])
    (fun s => if s = "a" then -1 else if s = "b" then 4 else if s = "e" then 2 else 1)
    (by real_defined [rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting] at hΦ

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.1.2.9 #155: splitting into two integrals. -/
theorem rubi01_01_02_09Rule087LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule087LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.conditions
      rubi01_01_02_09Rule087LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.body
        rubi01_01_02_09Rule087LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.result
      rubi01_01_02_09Rule087LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule087LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (d + e * t) (m + 1) = W1 at *
  generalize P.pow (a + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  field_simp
  subst hz1 hz2
  grind

theorem rubi01_01_02_09Rule087LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real : rubi01_01_02_09Rule087LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents
  .real :=
  rubi01_01_02_09Rule087LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule087LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex : rubi01_01_02_09Rule087LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_09Rule087LinearPowerTimesLinearTimesQuadraticBinomialPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_09Rule085TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule085TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_09Rule085TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_09Rule085TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_09Rule085TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule085TwoLinearPowersTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, Hg1, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(c * d ^ 2) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hs_1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = (-(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x)
      * (d + e * x) := by field_simp; ring
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(c * d) / e ^ 2) ∧ I.lt 0 d) := by
    refine Or.inr ⟨?_, ?_⟩
    · rw [show -(c * d) / e ^ 2 = (-(c * d ^ 2) / e ^ 2) * d⁻¹ by (field_simp)]
      exact (L.lt_mul _ _ Hg1 (L.lt_inv _ Hg2))
    · exact Hg2
  have hj1 := L.conj (-(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x) (d + e * x) (-(c
      * d) / e ^ 2) d p hc_1 (by field_simp; ring)
  have hj1d := hj1.1.1 (by rw [← hs_1]; exact H9)
  have hp1 : P.powDefined (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) p ∧ P.pow (-(c * d ^ 2) / e ^ 2 + c
      * x ^ 2) p = P.pow (-(c * d ^ 2) / e ^ 2 * d⁻¹ + c * e⁻¹ * x) p * P.pow (d + e * x) p :=
      ⟨H9, by rw [hs_1, hj1.2 (by rw [← hs_1]; exact H9)]⟩
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := d + e * x) (e := m + p) (r := P.pow (d + e * x) m * P.pow (d + e
      * x) p) 1 1 0 H7 hj1d.2
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp2.1, H8⟩, ⟨(L.root_of_pos _ Hg2).2, H1⟩, hj1d.1⟩, ?_⟩
  ring

theorem rubi01_01_02_09Rule085TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_01_02_09Rule085TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_01_02_09Rule085TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_09Rule085TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_09Rule085TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule085TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_02_09Rule095LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule095LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.conditions rubi01_01_02_09Rule095LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.body rubi01_01_02_09Rule095LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.result rubi01_01_02_09Rule095LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule095LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + e * x) (e := 3 * 2⁻¹) (r := I.root (d + e * x) 2 * (d + e
      * x)) 1 H5
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : I.root (a + c
      * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (f + g * x) 2 * h)
  have hn2 := L.ne_zero_of_root_ne_zero H7 hn1
  have hn3 : -a - c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + c * x ^ 2) 2 * h + 1 * L.root_sq _ H7)
  refine ⟨⟨⟨⟨hr1, H6⟩, H7, hn4⟩, hr1, ⟨H6, H7⟩, H8⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))
  have hn6 : I.root (f + g
      * x) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn7 := L.ne_zero_of_root_ne_zero H6 hn6
  have hn8 : -f - g * x ≠ 0 := fun h => hn7 (by linear_combination -h)
  have hn9 : I.root (f + g * x) 2 ≠ 0 := fun h => hn8 (by
    linear_combination -I.root (f + g * x) 2 * h + 1 * L.root_sq _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H6
  generalize I.root (d + e * x) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi01_01_02_09Rule095LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_09Rule095LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_09Rule095LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_09Rule095LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_09Rule095LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule095LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting.conditions rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting.body rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting.result rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨⟨ha0, hb⟩, ha, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h0⟩ := hF
  have h3 : I.lt 0 (-1 * b * a⁻¹) := by
    rw [show -1 * b * a⁻¹ = -(b * a⁻¹) by ring]
    exact L.lt_neg _ hb
  have h4 := (L.root_of_pos _ h3).1
  have h5 := L.root_sq _ h4
  generalize I.root (-1 * b * a⁻¹) 2 = r at *
  have h6 : a + b * x ^ 2 = a * ((1 + -1 * r * x) * (1 + r * x)) := by
    have h7 : a * r ^ 2 = -b := by rw [h5]; field_simp
    linear_combination x ^ 2 * h7
  rw [h6] at h2 h0 ⊢
  obtain ⟨h9, h10⟩ := L.root_mul_eq_root_mul_root _ _ ha h2
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.root_mul_of_positive_weighted_sum (1 + -1 * r * x) (1 + r * x) 1 1 h11 h11 (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h9
  have h15 := L.root_of_pos a ha
  have h16 := L.root_ne_zero h15.1 h15.2
  rw [h10, h12.2 h9] at h0 ⊢
  have h17 : (e + f * x) * I.root (c + d * x) 2 * I.root (1 + -1 * r * x) 2 * I.root (1 + r
      * x) 2 ≠ 0 :=
    fun h => h0 (by linear_combination I.root a 2 * h)
  exact ⟨⟨⟨⟨h1, ⟨ha0, h4⟩, h13⟩, ⟨ha0, h4⟩, h14⟩, h17⟩, ⟨h15.1, h16⟩, by
    rw [one_mul, one_mul, one_mul, ← mul_inv]; exact congrArg _ (by ring)⟩

theorem rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting_holds_real : rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting_holds_complex : rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule100OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Factor the quadratic away from the cut of its normalized radicand. -/
def rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting with
  id := "integration.rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))]
  description := "Factor the quadratic away from the cut of its normalized radicand" }

def rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = 4`, `c = d = e = f = 1`, at `x = (1 + Complex.I) / 2`. -/
theorem rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have O := InterpretationLawsNearPoint.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have onePos : I.lt 0 1 := by simpa using O.lt_nat 1 one_ne_zero
  have hF := hF.self_of_nhds
  simp only [rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_01_02_09Rule101OneOverProductOfSqrtLinearAndLinearAndSqrtQuadraticBinomialRewriting, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  try simp only [L.pow.pow_two, L.pow.pow_neg_one] at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  casesm* _ ∧ _
  have hW : I.rootDefined (a + b * t ^ 2) 2 := by assumption
  have hneg : FieldInterpretation.complex.lt (b * a⁻¹) 0 := by assumption
  have hn := (complex_lt_iff _ _).1 hneg
  have hs : -1 * b * a⁻¹ ∈ Complex.slitPlane := by
    rw [show (-1 : ℂ) * b * a⁻¹ = -(b * a⁻¹) by ring, Complex.mem_slitPlane_iff]
    exact Or.inl (by simpa using hn.2.2)
  have hD := rootDefined_complex_of_mem_slitPlane E hs
  have hq := L.root_sq _ hD
  generalize I.root (-1 * b * a⁻¹) 2 = q at *
  have hA : a ≠ 0 := by assumption
  have hB : b ≠ 0 := by assumption
  let W : ℂ → ℂ := fun x => a + b * x ^ 2
  let U : ℂ → ℂ := fun x => 1 + b * x ^ 2 * a⁻¹
  have fac : ∀ x, U x = a⁻¹ * W x := fun x => by dsimp [U, W]; field_simp [hA] <;> ring
  have hd : HasDerivAt W (b * (2 * t)) t := by
    simpa [W] using (((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a
  have slope : HasNonzeroDerivativeNear t U := by
    refine (((HasNonzeroDerivativeNear.sq t).const_mul (mul_ne_zero hB (inv_ne_zero hA))).const_add 1).congr ?_
    intro x
    dsimp [U] <;> ring
  refine ⟨⟨.of_forall (fun _ => by first | exact hA | exact ⟨hA, trivial⟩ | tauto), slope⟩, fun cut => ?_⟩
  have hU : I.rootDefined (U t) 2 := rootDefined_complex_of_mem_slitPlane E cut
  have u0 : U t ≠ 0 := Complex.slitPlane_ne_zero cut
  have w0 : W t ≠ 0 := fun h => u0 (by rw [fac, h, mul_zero])
  have wR := (L.root_sq_eq_and_root_ne_zero ⟨hW, w0⟩).2.2.2
  have fact : (1 + -1 * q * t) * (1 + q * t) = U t := by
    dsimp [U]
    linear_combination -t^2 * hq
  have huv := O.root_mul_of_positive_weighted_sum (1 + -1 * q * t) (1 + q * t) 1 1 onePos onePos (by ring)
  obtain ⟨hU1, hV1⟩ := huv.1.1 (fact.symm ▸ hU)
  have eUV := huv.2 (fact.symm ▸ hU)
  rw [fact] at eUV
  have uv0 := fact.symm ▸ u0
  have uR := (L.root_sq_eq_and_root_ne_zero ⟨hU1, left_ne_zero_of_mul uv0⟩).2.2.2
  have vR := (L.root_sq_eq_and_root_ne_zero ⟨hV1, right_ne_zero_of_mul uv0⟩).2.2.2
  refine ⟨?_, ?_, L.hasDerivAt_scaled_root_div_root_eq_zero (inv_ne_zero hA) hd hW w0 hU fac, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or, mul_inv, one_mul] at *
  all_goals try casesm* _ ∧ _
  all_goals try (solve | repeat' apply And.intro <;> first | assumption | trivial)
  change I.root (U t) 2 * (I.root (W t) 2)⁻¹ * _ = _
  rw [eUV]
  generalize I.root (1 + -1 * q * t) 2 = R at uR ⊢
  generalize I.root (1 + q * t) 2 = S at vR ⊢
  generalize I.root (W t) 2 = T at wR ⊢
  field_simp

end

end OSR.Rubi
