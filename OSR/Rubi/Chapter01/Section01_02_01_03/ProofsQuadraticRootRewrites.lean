module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules002To027
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules013To115
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.FractionalPower.WithExt
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Quadratic rewrites involving a root -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The root substitution needs a rational order and a nonzero slope. -/
def rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope : CalculusRule := { rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution with
  id := "integration.rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:95"
  conditions := [.rat (.var "m"),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope.heads : List HeadSemantics := rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.heads

theorem rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope.x rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope.conditions rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope.body rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope.result
      rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope.integrals rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"d", "e", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.linear_of_linear_root_substitution_common_denominator K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))) (.pow
    (.quadratic_trinomial_of_linear_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.int _) (by
    decide))

theorem rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope.heads rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope.heads, rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope.heads, rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope.heads rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope.heads, rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitutionWithDenominatorAndSlope.heads, rubi01_02_01_03Rule019TwoLinearPowersOverQuadraticSubstitution.heads]) _ rfl)⟩

/-- Only the quadratic power is split; the affine powers are unchanged. -/
def rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant : CalculusRule := { rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingAnyCoefficients with
  id := "integration.rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:103"
  conditions := [.int (.var "p"),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))] }

theorem rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant.conditions rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant.body rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant.result rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant, rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingAnyCoefficients, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hc, -⟩ := hc
  have hroot : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by tauto
  obtain ⟨⟨hU, hV⟩, hQ⟩ := hF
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
  refine ⟨⟨⟨⟨hU, hV⟩, hroot, Ap.1⟩, hroot, Bp.1⟩, ⟨cp.1, zpow_ne_zero k hc⟩, ?_⟩
  have hk : A ^ k * B ^ k = c ^ k * Q ^ k := by rw [← mul_zpow, h, mul_zpow]
  rw [mul_assoc _ (A ^ k) (B ^ k), hk]
  field_simp [zpow_ne_zero k hc]

noncomputable def rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant.heads : List HeadSemantics := []

theorem rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant_holds_real : rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant.heads],
    fun E _ => rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

private theorem rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant_holds_off_all_cuts :
    rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant.HoldsOffAllCutsWithHeads rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant.heads],
    fun E _ => rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant_holds_complex :
    rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["m", "n", "p"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewritingWithDefinedDiscriminant_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
