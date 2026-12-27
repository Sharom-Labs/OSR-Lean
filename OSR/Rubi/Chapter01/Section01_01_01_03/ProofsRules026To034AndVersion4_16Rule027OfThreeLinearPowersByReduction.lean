module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules025To056WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules022To029OfThreeLinearPowers
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearPowerRuleCopies
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_01_03.Lemmas
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsVersion4_16Rule027OfThreeLinearPowersByReduction
import OSR.Rubi.Chapter01.Section01_01_01_03.RuleLemmas
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator_holds_real_integer_exponents : rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator.Holds .real :=
  rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm_holds_of_laws_integer_exponents_for_split_result DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator.conditions (.tail _ (.head _))

theorem rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator_holds_complex_integer_exponents : rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator.Holds .complex :=
  rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm_holds_of_laws_integer_exponents_for_split_result DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator.conditions (.tail _ (.head _))

theorem rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator_holds_real_integer_exponents : rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator.Holds .real :=
  rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm_holds_of_laws_integer_exponents_for_split_result DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator.conditions (.tail _ (.head _))

theorem rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator_holds_complex_integer_exponents : rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator.Holds .complex :=
  rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm_holds_of_laws_integer_exponents_for_split_result DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator.conditions (.tail _ (.head _))

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision_holds_real_integer_exponents : rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision.Holds .real :=
  Section01_01_01_03.middle_linear_power_lowering_holds DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff
    rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision.conditions 0 (by decide) (.tail _ (.head _)) (by simp [rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision])

theorem rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision_holds_complex_integer_exponents : rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision.Holds .complex :=
  Section01_01_01_03.middle_linear_power_lowering_holds DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff
    rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision.conditions 0 (by decide) (.tail _ (.head _)) (by simp [rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision])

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `r1113c30` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Rule030ThreeLinearPowersReduction with
    id := rubi01_01_01_03Rule030ThreeLinearPowersReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0),
    .int (.var "m")] ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #30: lowering `m` by 2. -/
theorem rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate.conditions
      rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate.result
      rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Rule030ThreeLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hn1, hi1, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd4.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a + b * t) (m + (-2)) = P.pow (a + b * t) m / (a + b * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + (-2)) = W2 at *
  generalize P.pow (c + d * t) (n + 1) = W3 at *
  generalize P.pow (e + f * t) (p + 1) = W4 at *
  generalize P.pow (a + b * t) m = W5 at *
  generalize P.pow (c + d * t) n = W6 at *
  generalize P.pow (e + f * t) p = W7 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : m + n + p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate_holds_off_all_cuts : rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `r1113c33` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def rubi01_01_01_03Rule033ThreeLinearPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Rule033ThreeLinearPowersReduction with
    id := rubi01_01_01_03Rule033ThreeLinearPowersReduction.id ++ "Nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .or (.or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "n")))) (.int (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3))),
    .or (.or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "n")))) (.gt (.int 0) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3))),
    .or (.or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "p")))) (.int (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3))),
    .or (.or (.int (.var "n")) (.int (.app2 .mul (.int 2) (.var "p")))) (.gt (.int 0) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 3)))] ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #33: raising `m` by 1. -/
theorem rubi01_01_01_03Rule033ThreeLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule033ThreeLinearPowersReductionNondegenerate.conditions
      rubi01_01_01_03Rule033ThreeLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Rule033ThreeLinearPowersReductionNondegenerate.result
      rubi01_01_01_03Rule033ThreeLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule033ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Rule033ThreeLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, hl1, -, -, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : b * e + -(a * f) = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2 hz3
  grind

theorem rubi01_01_01_03Rule033ThreeLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Rule033ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule033ThreeLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_03Rule033ThreeLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Rule033ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule033ThreeLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1113c28` with the conditions `b ≠ 0` and `b e - a f ≠ 0`. -/
def rubi01_01_01_03Rule028ThreeLinearPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Rule028ThreeLinearPowersReduction with
    id := rubi01_01_01_03Rule028ThreeLinearPowersReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 1),
    .or (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m"))) (.int (.var "p")),
    .or (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m"))) (.int (.app2 .add (.var "m") (.var "n"))),
    .or (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.app2 .add (.var "n") (.var "p")))) (.int (.var "p")),
    .or (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.app2 .add (.var "n") (.var "p")))) (.int (.app2 .add (.var "m") (.var "n"))),
    .or (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.int (.var "m"))) (.int (.var "p")),
    .or (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.int (.var "m"))) (.int (.app2 .add (.var "m") (.var "n"))),
    .or (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.int (.app2 .add (.var "n") (.var "p")))) (.int (.var "p")),
    .or (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.int (.app2 .add (.var "n") (.var "p")))) (.int (.app2 .add (.var "m") (.var "n"))),
    .or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))) (.int (.var "p")),
    .or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))) (.int (.app2 .add (.var "m") (.var "n"))),
    .or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.app2 .add (.var "n") (.var "p")))) (.int (.var "p")),
    .or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.app2 .add (.var "n") (.var "p")))) (.int (.app2 .add (.var "m") (.var "n")))] ++ [.ne (.var "b") (.int 0), .ne (.app2
      .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #28: raising `m` by 1 and lowering `n` by 2. -/
theorem rubi01_01_01_03Rule028ThreeLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule028ThreeLinearPowersReductionNondegenerate.conditions
      rubi01_01_01_03Rule028ThreeLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Rule028ThreeLinearPowersReductionNondegenerate.result
      rubi01_01_01_03Rule028ThreeLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule028ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Rule028ThreeLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hl2, -, -, -, -, -, -, -, -, -, -, -, -, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd4.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t) (n + (-2)) = P.pow (c + d * t) n / (c + d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp3 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + (-2)) = W2 at *
  generalize P.pow (a + b * t) (m + 1) = W3 at *
  generalize P.pow (e + f * t) (p + 1) = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (a + b * t) m = W6 at *
  generalize P.pow (e + f * t) p = W7 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : b * e + -(a * f) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

theorem rubi01_01_01_03Rule028ThreeLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Rule028ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule028ThreeLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_03Rule028ThreeLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Rule028ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule028ThreeLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1113c32` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Rule032ThreeLinearPowersReductionCopy with
    id := "integration.rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate"
    conditions := rubi01_01_01_03Rule032ThreeLinearPowersReductionCopy.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #32: lowering `m` by 2. -/
theorem rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate.conditions
      rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate.result
      rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Rule032ThreeLinearPowersReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hn1, hi1, hi2, hi3, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd4.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a + b * t) (m + (-2)) = P.pow (a + b * t) m / (a + b * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + (-2)) = W2 at *
  generalize P.pow (c + d * t) (n + 1) = W3 at *
  generalize P.pow (e + f * t) (p + 1) = W4 at *
  generalize P.pow (a + b * t) m = W5 at *
  generalize P.pow (c + d * t) n = W6 at *
  generalize P.pow (e + f * t) p = W7 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : m + n + p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate_holds_off_all_cuts : rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `r1113c34` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def rubi01_01_01_03Rule034ThreeLinearPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Rule034ThreeLinearPowersReductionCopy with
    id := "integration.rubi01_01_01_03Rule034ThreeLinearPowersReductionNondegenerate"
    conditions := rubi01_01_01_03Rule034ThreeLinearPowersReductionCopy.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #34: raising `m` by 1. -/
theorem rubi01_01_01_03Rule034ThreeLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule034ThreeLinearPowersReductionNondegenerate.conditions
      rubi01_01_01_03Rule034ThreeLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Rule034ThreeLinearPowersReductionNondegenerate.result
      rubi01_01_01_03Rule034ThreeLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule034ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Rule034ThreeLinearPowersReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hi1, hi2, hi3, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : b * e + -(a * f) = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2 hz3
  grind

theorem rubi01_01_01_03Rule034ThreeLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Rule034ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule034ThreeLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_03Rule034ThreeLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Rule034ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule034ThreeLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.exponentMinusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerMPlusOneOfLinearAB
  _root_.OSR.Toolkit.productOfLinearPowersNAndP _root_.OSR.Toolkit.reciprocalOfBTimesMPlusOne _root_.OSR.Toolkit.threeLinearPowersByPartsBoundaryTerm _root_.OSR.Toolkit.derivativeOfLinearPower
  _root_.OSR.Toolkit.threeLinearPowersByPartsRemainingIntegrand _root_.OSR.Toolkit.negativeReciprocalOfBTimesMPlusOne _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm _root_.OSR.Toolkit.productOfLinearPowersMNMinusOneP
  _root_.OSR.Toolkit.cTimesFirstPlusDTimesSecondIntegral _root_.OSR.Toolkit.integrandsOfLinearFactorSplit _root_.OSR.Toolkit.productOfThreeLinearPowers _root_.OSR.Toolkit.integrandsWithMiddleLinearPowerLowered
  _root_.OSR.Rubi.Section01_01_01_03.integrandsLoweringFirstExponent _root_.OSR.Toolkit.linearABTimesLinearPowersKAndP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #29: one factor `c + d x` is distributed. -/
theorem rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
  :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator.conditions
      rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator.body
      rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator.result rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator.integrals :=
        by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul c).add (h2.const_mul d) using 1
  rw [K.pow_eq_pow_mul_zpow (-1) hC0 (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_one]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator_holds_real : rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator_holds_complex : rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule029ThreeLinearPowersReductionSplitNumerator_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- Release #31: one factor `c + d x` is distributed. -/
theorem rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
  :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator.conditions
      rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator.body
      rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator.result rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator.integrals :=
        by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul c).add (h2.const_mul d) using 1
  rw [K.pow_eq_pow_mul_zpow (-1) hC0 (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_one]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator_holds_real : rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator_holds_complex : rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule031ThreeLinearPowersReductionSplitNumerator_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- Release #27: `c + d x = (c - a d / b) + (d / b) (a + b x)`. -/
theorem rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
  (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision.conditions
      rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision.body
      rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision.result
        rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision.integrals := by
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision])
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb
  simp [rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (c - a * (d * b⁻¹))).add (h2.const_mul (d * b⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (1) hA0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow (-1) hC0
    (show n + -1 = n + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * t) m = U, P.pow (c + d * t) n = V
  simp only [zpow_neg, zpow_ofNat]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision_holds_real : rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision.HoldsForAllExponents
  .real :=
  rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem
  rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision_holds_complex : rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule027ThreeLinearPowersReductionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_01_03Rule026ThreeLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_03Rule026ThreeLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_03Rule026ThreeLinearPowersReduction with
  id := rubi01_01_01_03Rule026ThreeLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Rule026ThreeLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.var "e"))) (.int 0), .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)]}

theorem rubi01_01_01_03Rule026ThreeLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule026ThreeLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Rule026ThreeLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Rule026ThreeLinearPowersReductionNondegenerate.result rubi01_01_01_03Rule026ThreeLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Rule026ThreeLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule026ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Rule026ThreeLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = -n - p - 3 := by linear_combination hq1
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - p - 3) + 1) (r := P.pow (a + b
      * x) (-n - p - 3) * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x) (e := (-n - p - 3) + 1 + -1) (r := P.pow (a + b
      * x) (-n - p - 3)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H7 (by linear_combination h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : ((-n - p - 3) + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show ((-n - p - 3) + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) = (-1) * (a * d - b
        * c) * (a * f - b * e) * (n + p + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (H9)
  refine ⟨⟨⟨hp1.1, H11⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : (-n - p - 3) + 1 ≠ 0 := fun h => H9 (by linear_combination -h)
  have hn5 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p - 3) = X3 at *
  generalize eD1 : (-n - p - 3) + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_03Rule026ThreeLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Rule026ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_03Rule026ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule026ThreeLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Rule026ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_03Rule026ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_03Rule030ThreeLinearPowersReduction_holds_complex_integer_exponents : rubi01_01_01_03Rule030ThreeLinearPowersReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction, rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction])
      have h2 := h (.int (.var "m")) (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule030ThreeLinearPowersReduction_holds_complex : rubi01_01_01_03Rule030ThreeLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction, rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Rule030ThreeLinearPowersReduction_holds_real : rubi01_01_01_03Rule030ThreeLinearPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction, rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_03Rule030ThreeLinearPowersReduction_holds_real_integer_exponents : rubi01_01_01_03Rule030ThreeLinearPowersReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction, rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction])
      have h2 := h (.int (.var "m")) (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule030ThreeLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule032ThreeLinearPowersReduction_holds_complex : rubi01_01_01_03Rule032ThreeLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule032ThreeLinearPowersReduction, rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Rule032ThreeLinearPowersReductionCopy]) (by simp)
    rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Rule032ThreeLinearPowersReduction_holds_real : rubi01_01_01_03Rule032ThreeLinearPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule032ThreeLinearPowersReduction, rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Rule032ThreeLinearPowersReductionCopy]) (by simp)
    rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction_holds_complex : rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction, rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Rule030ThreeLinearPowersReduction]) (by simp)
    rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction_holds_real : rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction, rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Rule030ThreeLinearPowersReduction]) (by simp)
    rubi01_01_01_03Rule030ThreeLinearPowersReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction, rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction])
      have h2 := h (.int (.var "m")) (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction, rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction])
      have h2 := h (.int (.var "m")) (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule027ThreeLinearPowersReductionNondegenerate_holds_complex_integer_exponents
