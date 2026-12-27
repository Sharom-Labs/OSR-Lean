module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules021To040OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules041To066OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.SymbolicDerivative.IntervalBounds

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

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
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- 1.2.1.4 #38: rewriting as the same integral. -/
theorem rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluated.conditions
      rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluated.body rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluated.result
      rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule038TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.1.4 #40: rewriting as the same integral. -/
theorem rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.body rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule040TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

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

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, -, Hg1, Hg2, -, -, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H2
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
  refine ⟨⟨⟨hp2.1, H8⟩, ⟨(L.root_of_pos _ Hg2).2, H2⟩, hj1d.1⟩, ?_⟩
  ring

theorem rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
