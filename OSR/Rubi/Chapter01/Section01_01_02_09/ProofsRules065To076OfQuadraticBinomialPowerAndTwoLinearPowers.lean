module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules038To065OfQuadraticBinomialPower
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules066To090WithPowersOfLinearAndQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.SymbolicDerivative.IntervalBounds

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

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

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

/-- 1.1.2.9 #146: rewriting as the same integral. -/
theorem rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.body rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_09Rule076TwoLinearPowersTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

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

/-- 1.1.2.9 #136: raising `m` by 1 and `n` by 1 and lowering `p` by 1. -/
theorem rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction.body
        rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hm1, hm2, hk3, hn2, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => f + g * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hbc.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + (-1)) = P.pow (a + c * t ^ 2) p / (a + c * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f + g * t) (n + 1) = P.pow (f + g * t) n * (f + g * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + c * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 2) p = W2 at *
  generalize P.pow (f + g * t) (n + 1) = W3 at *
  generalize P.pow (d + e * t) (m + 1) = W4 at *
  generalize P.pow (f + g * t) n = W5 at *
  generalize P.pow (d + e * t) m = W6 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz3 : a + c * t ^ 2 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  have h1 : m * (c * d ^ 2 + a * e ^ 2) = 0 := mul_eq_zero.2 hm1
  have h2 : c * (m + p) = 0 := mul_eq_zero.2 hm2
  push_cast
  linear_combination W2 * W5 * W6 * (f + g * t) * h1 +
    W2 * W5 * W6 * (f + g * t) * 2 * e * t * (d + e * t) * h2

theorem rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .real :=
  rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_off_all_cuts : rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_09Rule065TwoLinearPowersTimesQuadraticBinomialPowerReduction_holds_off_all_cuts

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

end

end OSR.Rubi
