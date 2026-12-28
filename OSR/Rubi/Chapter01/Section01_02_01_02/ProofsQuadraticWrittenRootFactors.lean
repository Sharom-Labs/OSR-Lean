module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRule045AndUnreleasedRule129
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Toolkit.DefinedCondition

@[expose] public section
noncomputable section

/-! # Quadratic roots and the actual divisors in factorizations -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Split only the quadratic power, leaving the affine power at its own order. -/
def rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant : CalculusRule := { rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients with
  id := "integration.rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:45"
  conditions := [.int (.var "p"),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))] }

theorem rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant.conditions rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant.body rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant.result rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant, rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, 
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hc, -⟩ := hc
  have hroot : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by tauto
  obtain ⟨hU, hQ⟩ := hF
  set r := I.root (b ^ 2 + -1 * 4 * a * c) 2
  have hr : r ^ 2 = b ^ 2 + -1 * 4 * a * c := L.root_sq _ hroot
  set Q := a + b * x + c * x ^ 2
  set A := b * 2⁻¹ + -1 * r * 2⁻¹ + c * x
  set B := b * 2⁻¹ + r * 2⁻¹ + c * x
  have h : A * B = c * Q := by
    dsimp [A, B, Q]
    linear_combination (-1 / 4 : 𝕜) * hr
  have hA := left_ne_zero_of_mul (h.symm ▸ mul_ne_zero hc (L.pow.ne_zero _ _ hQ))
  have hB := right_ne_zero_of_mul (h.symm ▸ mul_ne_zero hc (L.pow.ne_zero _ _ hQ))
  have Ap := L.pow_eq_of_zpow_eq (v := A) (e := (k : 𝕜)) k hA rfl rfl
  have Bp := L.pow_eq_of_zpow_eq (v := B) (e := (k : 𝕜)) k hB rfl rfl
  have cp := L.pow_eq_of_zpow_eq (v := c) (e := (k : 𝕜)) k hc rfl rfl
  have Qp := L.pow_eq_of_zpow_eq (v := Q) (e := (k : 𝕜)) k (L.pow.ne_zero _ _ hQ) rfl rfl
  simp only [Ap.2, Bp.2, cp.2, Qp.2]
  refine ⟨⟨⟨hU, hroot, Ap.1⟩, hroot, Bp.1⟩, ⟨cp.1, zpow_ne_zero k hc⟩, ?_⟩
  have hk : A ^ k * B ^ k = c ^ k * Q ^ k := by rw [← mul_zpow, h, mul_zpow]
  rw [mul_assoc _ (A ^ k) (B ^ k), hk]
  field_simp [zpow_ne_zero k hc]

noncomputable def rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant.heads rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant.heads],
    fun E _ => rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant.heads rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant.heads],
    fun E _ => rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant_holds_complex :
    rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_02Rule045LinearPowerTimesQuadraticPowerRewritingWithDefinedDiscriminant_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

/-- Partial fractions need a nonzero leading coefficient and a nonzero displayed square root. -/
def rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots : CalculusRule := { rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients with
  id := "integration.rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:129"
  conditions := [.ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)] }

theorem rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots.conditions rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots.body rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots.result rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots, rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H6, Hr, Hz⟩ := hc
  have H2 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  have hn1 : 4 * c * (a + b * x + c * x ^ 2) ≠ 0 := by
    rw [show 4 * c * (a + b * x + c * x ^ 2) = 4 * c * (a + b * x + c * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hF)
  have hn2 : b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2
        * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c
        * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  refine ⟨⟨⟨Hr, hn3⟩, Hr, hn5⟩,
      ⟨⟨Hr, Hr,
      (L.root_ne_zero Hr H2)⟩, Hr, Hr,
      (L.root_ne_zero Hr H2)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero Hr H2)
  have hs1 := L.root_sq _ Hr
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X1 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X1 * 2⁻¹ + c * x = D1 at *
  generalize eD2 : b * 2⁻¹ + X1 * 2⁻¹ + c * x = D2 at *
  generalize eD3 : (-b ^ 2 + X1 ^ 2) / ((-1) * 4 * c) + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots_holds_real : rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots.HoldsForAllExponents .real := rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots_holds_complex :
    rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 => rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

end OSR.Rubi
