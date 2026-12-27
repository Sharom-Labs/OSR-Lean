module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules014To025WithPowersOfLinearInSin
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules026To046WithPowersOfLinearInSinOrCos
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.Holds .real := by
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.body (rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.integrals[0]!).2 (rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummand rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.result) (Section04.leftFactorOfSecondSummand rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards t h
  have g0 := guards _ (show rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.conditions[0]! ∈ rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.conditions by simp [rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion])
  have g1 := guards _ (show rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.conditions[1]! ∈ rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.conditions by simp [rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion])
  norm_num [rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real] at g0 g1
  have nz : env "b" ≠ 0 := by
    intro hz
    rw [hz] at g0 g1
    norm_num at g0 g1
    simp [g1] at g0
  norm_num [rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion, Section04.leftFactorOfFirstSummand, Section04.leftFactorOfSecondSummand, Toolkit.leftFactorOrZero, Defined, eval, FieldInterpretation.real, nz] at h ⊢
  obtain ⟨⟨m, hm, bm⟩, n, hn, bn⟩ := h
  have hm' : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hm]; simp)
  have plus : (m+1 < 0) → env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 := fun hh => bm (by omega)
  have lift : (env "a" + env "b" * Real.sin (env "e" + env "f"*t))^(m+1) =
      (env "a" + env "b" * Real.sin (env "e" + env "f"*t))^m * (env "a" + env "b" * Real.sin (env "e" + env "f"*t)) := by
    by_cases zero : env "a" + env "b" * Real.sin (env "e" + env "f"*t) = 0
    · have hpos : 0 ≤ m := by by_contra! hneg; exact bm hneg zero
      obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hpos
      rw [zero, mul_zero, zero_zpow _ (by omega)]
    · exact zpow_add_one₀ zero _
  simp only [hm,hn,hm',Option.some.injEq, exists_eq_left',lift]
  refine ⟨⟨bm,bn⟩,⟨plus,bn⟩,?_⟩
  field_simp [nz]
  ring

theorem rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion_holds_complex_integer_exponents : rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.Holds .complex := by
  apply Toolkit.holds_const_mul_integral_add_const_mul_integral rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.body (rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.integrals[0]!).2 (rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.integrals[1]!).2 (Section04.leftFactorOfFirstSummand rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.result) (Section04.leftFactorOfSecondSummand rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards t h
  have g0 := guards _ (show rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.conditions[0]! ∈ rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.conditions by simp [rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion])
  have g1 := guards _ (show rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.conditions[1]! ∈ rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.conditions by simp [rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion])
  norm_num [rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion, Condition.Holds, Defined, eval, FieldInterpretation.complex] at g0 g1
  have nz : env "b" ≠ 0 := by
    intro hz
    rw [hz] at g0 g1
    norm_num at g0 g1
    simp [g1] at g0
  norm_num [rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion, Section04.leftFactorOfFirstSummand, Section04.leftFactorOfSecondSummand, Toolkit.leftFactorOrZero, Defined, eval, FieldInterpretation.complex, nz] at h ⊢
  obtain ⟨⟨m, hm, bm⟩, n, hn, bn⟩ := h
  have hm' : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hm]; simp)
  have plus : (m+1 < 0) → env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 := fun hh => bm (by omega)
  have lift : (env "a" + env "b" * Complex.sin (env "e" + env "f"*t))^(m+1) =
      (env "a" + env "b" * Complex.sin (env "e" + env "f"*t))^m * (env "a" + env "b" * Complex.sin (env "e" + env "f"*t)) := by
    by_cases zero : env "a" + env "b" * Complex.sin (env "e" + env "f"*t) = 0
    · have hpos : 0 ≤ m := by by_contra! hneg; exact bm hneg zero
      obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hpos
      rw [zero, mul_zero, zero_zpow _ (by omega)]
    · exact zpow_add_one₀ zero _
  simp only [hm,hn,hm',Option.some.injEq, exists_eq_left',lift]
  refine ⟨⟨bm,bn⟩,⟨plus,bn⟩,?_⟩
  field_simp [nz]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_03_01Rule021PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule037PowerOfLinearInSinTimesLinearInSinOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule009TwoPowersOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_03_01Rule006SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule005TwoPowersOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.3.1 #22: splitting into two integrals. -/
theorem rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.conditions rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.body
      rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.result rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : A * b + a * B = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hg1 hb10 hb20
    grind

theorem rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion_holds_real : rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion_holds_complex : rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule022TwoPowersOfLinearInSinTimesLinearInSinExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end

end OSR.Rubi
