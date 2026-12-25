module

public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To118
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.Algebraic
import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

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

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

open OSR.Toolkit (WeightedRecurrenceStep assignmentWithUAndX rewriting_holds_of_weighted_recurrence scaled_rewriting_holds_of_weighted_recurrence)

open OSR.Toolkit (quadratic_eq_mul_linear_of_root zpow_add_with_base_ne_zero)

open OSR.Toolkit (linear_eq_ratio_mul_linear)

omit [CharZero 𝕜] in
theorem rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluated.conditions rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluated.body
      rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluated.result rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluated.integrals := by
  intro env _ t source
  simpa [rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] using source

theorem rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_01_03Rule081TwoLinearPowersTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Rule100LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule100LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion.conditions rubi01_02_01_03Rule100LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion.body rubi01_02_01_03Rule100LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion.result rubi01_02_01_03Rule100LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule100LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + e * x) (e := 3 * 2⁻¹) (r := I.root (d + e * x) 2 * (d + e
      * x)) 1 H5
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : I.root (a + b * x + c
      * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (f + g * x) 2 * h)
  have hn2 := L.ne_zero_of_root_ne_zero H7 hn1
  have hn3 : -a - b * x - c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + b * x + c * x ^ 2) 2 * h + 1 * L.root_sq _ H7)
  refine ⟨⟨⟨⟨hr1, H6⟩, H7, hn4⟩, hr1, ⟨H6, H7⟩, H8⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))
  have hn6 : I.root (f + g
      * x) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x + c * x ^ 2) 2 * h)
  have hn7 := L.ne_zero_of_root_ne_zero H6 hn6
  have hn8 : -f - g * x ≠ 0 := fun h => hn7 (by linear_combination -h)
  have hn9 : I.root (f + g * x) 2 ≠ 0 := fun h => hn8 (by
    linear_combination -I.root (f + g * x) 2 * h + 1 * L.root_sq _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H6
  generalize I.root (d + e * x) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi01_02_01_03Rule100LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_03Rule100LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_03Rule100LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule100LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion_holds_complex : rubi01_02_01_03Rule100LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion.HoldsForAllExponents .complex := rubi01_02_01_03Rule100LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

end OSR.Rubi
