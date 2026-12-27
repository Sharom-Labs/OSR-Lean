module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.OffCutComplex
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules107To126WithSqrtOfQuadraticBinomialAndGeneralForms
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsLinearPowerHalfShift
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Linear powers beside quadratic roots, without half-integer selection tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers` without the condition that `c` is off the cut for `d = 0`; with principal values it doesn't hold. -/
def rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut : CalculusRule := { rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:178"
  conditions := [.or (.nint (.var "n")) (.eq (.var "d") (.int 0)),
    .defined (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))))),
    .or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.conditions rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.body rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.result rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.integrals :=
        by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, zpow_neg_one, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Bool.and_false, Bool.true_and, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨hn, hc, hab, hn10⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hc0 : P.powDefined c (n + -1 * 1 * 2⁻¹) := by
    have he : P.pow (2 : 𝕜) (-1) = 2⁻¹ := by
      simpa using L.pow.pow_int (2 : 𝕜) (-1)
    simpa only [mul_one, ← he] using hc.2
  obtain ⟨hr1, hR, hs, hv⟩ := linear_power_half_shift L H hn (.inr hc0) H8
  rw [hv]
  have H1 : e ≠ 0 := fun he => L.pow.ne_zero _ _ H7 (by simp [he])
  obtain ⟨hc1, hC⟩ := L.shift (e := n + 1 * 2⁻¹) (r := P.pow c (n + -1 * 1 * 2⁻¹) * c)
    1 1 hc0 rfl (by push_cast; ring) (by simp)
  obtain ⟨hm1, hm1v⟩ := L.shift (e := m + 1) (r := P.pow (e * x) m * (e * x))
    1 1 H7 rfl (by push_cast; ring) (by simp)
  obtain ⟨_, hm0v⟩ := L.shift (e := m + 1 + -1) (r := P.pow (e * x) m)
    1 0 H7 rfl (by push_cast; ring) (by simp)
  simp only [hC, hm1v, hm0v]
  have hn5 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hn3 : a + b * x ^ 2 ≠ 0 := by
    by_cases ha : a = 0
    · simpa [ha] using mul_ne_zero (hab.resolve_left (not_not_intro ha)) (pow_ne_zero 2 hn5)
    by_cases hb : b = 0
    · simpa [hb] using ha
    have hD : (0 : 𝕜) ^ 2 - 4 * a * b ≠ 0 := by
      rw [show (0 : 𝕜) ^ 2 - 4 * a * b = -4 * a * b by ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hb
    simpa using E.quadratic a 0 b x (hN.mono fun v hv => by simpa using hv.2) hD
  have hn4 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H9 hn3)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  have hn8 : e * (m + 1) ≠ 0 := mul_ne_zero H1 hn10
  have hn9 : 2 * e * (m + 1) ≠ 0 := by
    simpa only [mul_assoc] using mul_ne_zero two_ne_zero hn8
  refine ⟨⟨⟨hm1, ⟨hr1, H9⟩, hn4⟩, ⟨⟨⟨⟨⟨hc1, hc0⟩, hc1⟩, hc0⟩, hs⟩, hs⟩, hn5⟩,
      ⟨⟨⟨⟨⟨⟨hc0, hm1⟩, hr1⟩, H9⟩, hn8⟩, hn9⟩, fun _ => (L.pow.ne_zero _ _ H8), fun _ => hn3⟩,
      ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H9 hn3)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H9
  generalize P.pow (e * x) m = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize P.pow (c + d * x) n = X3 at *
  generalize P.pow c (n + -1 * 1 * 2⁻¹) = X4 at *
  generalize I.root (a + b * x ^ 2) 2 = X5 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X5 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(b * x ^ 2) + X5 ^ 2) + b * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

def rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_real :
    rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.heads], fun E _ =>
    rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.realWithHeads E) (QuadraticRadicandNonzeroLaw.realWithHeads E)
      root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_complex :
    rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.heads], fun E _ =>
    rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.complexWithHeads E) (QuadraticRadicandNonzeroLaw.complexWithHeads E)
      root_defined_of_pow_defined_of_not_int_complex⟩

/-- `rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers` without the condition that `c` is off the cut for `d = 0`; with principal values it doesn't hold. -/
def rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut : CalculusRule := { rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:186"
  conditions := [.or (.nint (.var "n")) (.eq (.var "d") (.int 0)),
    .defined (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))))),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "a") (.int 0)] }

theorem rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.conditions rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.body rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.result rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.integrals :=
        by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut, rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, zpow_neg_one, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, Bool.and_false, Bool.true_and, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨hn, hc, hn9, H5⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hc0 : P.powDefined c (n + -1 * 1 * 2⁻¹) := by
    have he : P.pow (2 : 𝕜) (-1) = 2⁻¹ := by
      simpa using L.pow.pow_int (2 : 𝕜) (-1)
    simpa only [mul_one, ← he] using hc.2
  obtain ⟨hr1, hR, hs, hv⟩ := linear_power_half_shift L H hn (.inr hc0) H8
  rw [hv]
  have H1 : e ≠ 0 := fun he => L.pow.ne_zero _ _ H7 (by simp [he])
  obtain ⟨hc1, hC⟩ := L.shift (e := n + 1 * 2⁻¹) (r := P.pow c (n + -1 * 1 * 2⁻¹) * c)
    1 1 hc0 rfl (by push_cast; ring) (by simp)
  obtain ⟨hm1, hm1v⟩ := L.shift (e := m + 1) (r := P.pow (e * x) m * (e * x))
    1 1 H7 rfl (by push_cast; ring) (by simp)
  obtain ⟨_, hm0v⟩ := L.shift (e := m + 1 + -1) (r := P.pow (e * x) m)
    1 0 H7 rfl (by push_cast; ring) (by simp)
  simp only [hC, hm1v, hm0v]
  have hn1 : I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (a + b * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (H10) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hn5 : a * e * (m + 1) ≠ 0 := mul_ne_zero (mul_ne_zero H5 H1) hn9
  have hn6 : 2 * a * e * (m + 1) ≠ 0 := by
    simpa only [mul_assoc] using mul_ne_zero two_ne_zero hn5
  have hn7 := L.ne_zero_of_root_ne_zero H9 H10
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨⟨hm1, ⟨hr1, H9⟩, hn1⟩, ⟨⟨⟨⟨hc1, hc0⟩, hc1⟩, hc0⟩, hs⟩, hn2⟩, ⟨⟨⟨⟨⟨⟨hc0,
      hm1⟩, hr1⟩, H9⟩, hn5⟩, hn6⟩, fun _ => (L.pow.ne_zero _ _ H8), fun _ => hn8⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H9
  generalize P.pow (e * x) m = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize P.pow (c + d * x) n = X3 at *
  generalize P.pow c (n + -1 * 1 * 2⁻¹) = X4 at *
  generalize I.root (a + b * x ^ 2) 2 = X5 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X5 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(b * x ^ 2) + X5 ^ 2) + b * x ^ 2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : -(b * x ^ 2) + X5 ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

def rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_real :
    rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.heads], fun E _ =>
    rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.realWithHeads E)
      root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_complex :
    rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut.heads], fun E _ =>
    rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.complexWithHeads E)
      root_defined_of_pow_defined_of_not_int_complex⟩

/-- For `d = 0` the root of `c + d x` in the new integral has no value at a `c` on the cut. -/
def rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers : CalculusRule := { rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut with
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:178"
  conditions := [.or (.nint (.var "n")) (.eq (.var "d") (.int 0)),
    .defined (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))))),
    .or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.ne (.var "d") (.int 0)) (.offCutComplex (.var "c"))] }

noncomputable def rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers_holds_real :
    rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.heads], fun E _ =>
    (rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.realWithHeads E) (QuadraticRadicandNonzeroLaw.realWithHeads E) root_defined_of_pow_defined_of_not_int_real).of_implied_conditions
      (.of_subset fun _ => List.mem_append_left _)⟩

theorem rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers_holds_off_all_cuts :
    rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.heads], fun E _ =>
    (rubi01_01_02_08Rule116XPowerTimesLinearPowerTimesSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.complexWithHeads E) (QuadraticRadicandNonzeroLaw.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex).of_implied_conditions
      (.of_subset fun _ => List.mem_append_left _)⟩

/-- For `d = 0` the root of `c + d x` in the new integral has no value at a `c` on the cut. -/
def rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers : CalculusRule := { rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut with
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:186"
  conditions := [.or (.nint (.var "n")) (.eq (.var "d") (.int 0)),
    .defined (.pow (.var "c") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))))),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .or (.ne (.var "d") (.int 0)) (.offCutComplex (.var "c"))] }

noncomputable def rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers_holds_real :
    rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.heads], fun E _ =>
    (rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real).of_implied_conditions
      (.of_subset fun _ => List.mem_append_left _)⟩

theorem rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers_holds_off_all_cuts :
    rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.heads], fun E _ =>
    (rubi01_01_02_08Rule124XPowerTimesLinearPowerOverSqrtQuadraticBinomialReductionWithDefinedPowers.withoutOffCut_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex).of_implied_conditions
      (.of_subset fun _ => List.mem_append_left _)⟩

end OSR.Rubi
