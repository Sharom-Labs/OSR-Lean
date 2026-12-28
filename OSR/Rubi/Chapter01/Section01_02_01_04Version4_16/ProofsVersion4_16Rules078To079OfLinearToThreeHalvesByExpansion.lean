module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules068To093WithSqrtOfLinearOrQuadratic
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one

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
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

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

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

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

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Version4_16Rule078LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule078LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion.conditions rubi01_02_01_04Version4_16Rule078LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion.body rubi01_02_01_04Version4_16Rule078LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion.result rubi01_02_01_04Version4_16Rule078LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule078LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + e * x) (e := 3 * 2⁻¹) (r := I.root (d + e * x) 2 * (d + e
      * x)) 1 H8
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : I.root (a + b * x + c
      * x ^ 2) 2 ≠ 0 := fun h => H11 (by linear_combination I.root (f + g * x) 2 * h)
  have hn2 := L.ne_zero_of_root_ne_zero H10 hn1
  have hn3 : -a - b * x - c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + b * x + c * x ^ 2) 2 * h + 1 * L.root_sq _ H10)
  refine ⟨⟨⟨⟨hr1, H9⟩, H10, hn4⟩, hr1, ⟨H9, H10⟩, H11⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hn6 : I.root (f + g
      * x) 2 ≠ 0 := fun h => H11 (by linear_combination I.root (a + b * x + c * x ^ 2) 2 * h)
  have hn7 := L.ne_zero_of_root_ne_zero H9 hn6
  have hn8 : -f - g * x ≠ 0 := fun h => hn7 (by linear_combination -h)
  have hn9 : I.root (f + g * x) 2 ≠ 0 := fun h => hn8 (by
    linear_combination -I.root (f + g * x) 2 * h + 1 * L.root_sq _ H9)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H9
  generalize I.root (d + e * x) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + b * x + c * x ^ 2) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi01_02_01_04Version4_16Rule078LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_04Version4_16Rule078LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule078LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule078LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion_holds_complex : rubi01_02_01_04Version4_16Rule078LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule078LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_04Version4_16Rule079LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule079LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.conditions rubi01_02_01_04Version4_16Rule079LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.body rubi01_02_01_04Version4_16Rule079LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.result rubi01_02_01_04Version4_16Rule079LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule079LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + e * x) (e := 3 * 2⁻¹) (r := I.root (d + e * x) 2 * (d + e
      * x)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : I.root (a + c
      * x ^ 2) 2 ≠ 0 := fun h => H10 (by linear_combination I.root (f + g * x) 2 * h)
  have hn2 := L.ne_zero_of_root_ne_zero H9 hn1
  have hn3 : -a - c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (a + c * x ^ 2) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (a + c * x ^ 2) 2 * h + 1 * L.root_sq _ H9)
  refine ⟨⟨⟨⟨hr1, H8⟩, H9, hn4⟩, hr1, ⟨H8, H9⟩, H10⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hn6 : I.root (f + g
      * x) 2 ≠ 0 := fun h => H10 (by linear_combination I.root (a + c * x ^ 2) 2 * h)
  have hn7 := L.ne_zero_of_root_ne_zero H8 hn6
  have hn8 : -f - g * x ≠ 0 := fun h => hn7 (by linear_combination -h)
  have hn9 : I.root (f + g * x) 2 ≠ 0 := fun h => hn8 (by
    linear_combination -I.root (f + g * x) 2 * h + 1 * L.root_sq _ H8)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H8
  generalize I.root (d + e * x) 2 = X1 at *
  generalize I.root (f + g * x) 2 = X2 at *
  generalize I.root (a + c * x ^ 2) 2 = X3 at *
  obtain rfl : d = -(e * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : f = -(g * x) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi01_02_01_04Version4_16Rule079LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_02_01_04Version4_16Rule079LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule079LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule079LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_02_01_04Version4_16Rule079LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule079LinearToThreeHalvesOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
