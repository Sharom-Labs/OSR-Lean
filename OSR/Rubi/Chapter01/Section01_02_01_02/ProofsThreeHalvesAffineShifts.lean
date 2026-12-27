module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
import Mathlib.Data.String.Basic
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: constant coefficient powers in the three-halves reduction -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The shifts in `m` only require the coefficient powers to be defined. -/
def rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases : CalculusRule := { rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction with
  id := "integration.rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:28"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0),
    .defined (.pow (.var "c") (.var "m")),
    .defined (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.var "m"))] }

/-- The heads `rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases.heads : List OSR.HeadSemantics := []

theorem rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases.conditions rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases.body rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases.result rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases, rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed,
    Bool.false_eq_true, false_and, true_and, false_or, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at hc
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, H1, hc, hs⟩ := hc
  have H2 := L.pow.ne_zero _ _ hc
  have hn3 := L.pow.ne_zero _ _ hs
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H4, H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 * (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2)) 1 H5
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hn2 : b * e - 2 * c * d ≠ 0 := fun h => hn3 (by linear_combination -h)
  have shift (u : 𝕜) (h : P.powDefined u m) (k : ℤ) :
      P.powDefined u (m + (k : 𝕜)) ∧ P.pow u (m + (k : 𝕜)) = P.pow u m * u ^ k :=
    L.shift (v := u) 1 k h (by simp) (by ring) (by simp)
  have hp3 := shift _ hs (-2)
  have hp4 := shift _ hc (-1)
  have hp5 := shift _ hs (-1)
  have hp6 := shift _ H4 (-1)
  push_cast at hp3 hp4 hp5 hp6
  have s₁ : m + -1 * 1 = m + -1 := by ring
  have s₂ : m + -1 * 2 = m + -2 := by ring
  simp only [s₁, s₂, zpow_neg, zpow_ofNat, zpow_neg_one, pow_one] at hp3 hp4 hp5 hp6 ⊢
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true] at H6 ⊢
  have hn5 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x) * ((d + e * x) / e ^ 2) by field_simp; ring, h, zero_mul])
  have hn6 : c * d + -1 * b * e + -1 * c * e * x ≠ 0 := fun h => hn5 (by linear_combination -h)
  have hn7 : P.pow c m * c⁻¹ * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 ≠ 0 := by
    rw [show P.pow c m * c⁻¹ * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = (P.pow c m * I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2) / (c) by (generalize P.pow c m = X5 at *; generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X2 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero ((L.pow_ne hc)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5)))) (H2)
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))⟩, ⟨hp5.1, hp4.1, hp6.1⟩, hn6⟩, ⟨⟨⟨hp3.1, ⟨hp4.1, hr1⟩, hn7⟩, hp4.1, mul_ne_zero ((L.pow_ne hc)) (inv_ne_zero (H2))⟩, fun _ => (L.pow.ne_zero _ _ H5)⟩, ?_⟩
  have hx1 : P.pow c m ≠ 0 := (L.pow_ne hc)
  have hx2 : I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))
  have hn8 : b * e - 2 * c * d ≠ 0 := fun h => hn2 (by linear_combination h)
  have hx3 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.root (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) 2 = X2 at *
  generalize P.pow (2 * c * d + -1 * b * e) m = X4 at *
  generalize P.pow c m = X5 at *
  generalize eD0 : 2 * c * d + -1 * b * e = D0 at *
  generalize eD1 : b * e - 2 * c * d = D1 at *
  generalize eD2 : d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = D2 at *
  generalize eD3 : d + e * x = D3 at *
  generalize eD4 : c * d + -1 * b * e + -1 * c * e * x = D4 at *
  field_simp
  subst eD0 eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases.heads rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases .real :=
  ⟨by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases.heads, AllHeadsHaveMeaning],
    fun E _ => rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases.heads rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases .complex :=
  ⟨by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases.heads, AllHeadsHaveMeaning],
    fun E _ => rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBasesWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases.withConstantsOffCut with id := "integration.rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBasesWithConstantsOffCut" }

/-- The heads of `rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBasesWithConstantsOffCut`. -/
noncomputable def rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBasesWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases.heads

theorem rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBasesWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBasesWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBasesWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases.heads]) rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases_holds_off_all_cuts

private noncomputable def sample (k : String) : ℝ :=
  if k = "a" then -2 else if k = "b" then -1 else if k = "m" then 3 / 2 else
  if k = "x" then 3 else 1

example : (∀ c ∈ rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases.conditions,
    ConditionHoldsWithPowers .real .real sample c) ∧
    DefinedWithPowers .real .real sample rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases.body := by
  norm_num [sample, rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionDefinedShiftBases,
    rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real,
    intValue?_eq_some_iff]

end
end OSR.Rubi
