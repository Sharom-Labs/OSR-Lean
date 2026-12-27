module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules039To067AndVersion4_16Rules011To012WithPowersOfBinomialAndTrinomial
public import OSR.Toolkit.LocallyConstantFactor
import Mathlib.Data.String.Basic
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Polynomial reductions with a defined leading power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The leading monomial is available wherever the source power of `x` is defined
if the source exponent is noninteger or the leading exponent is integer. -/
private theorem leading_power_defined (L : InterpretationLaws I P) (T : NonintegerPowerImpliesAllPowers P)
    {x n k : 𝕜} (hx : P.powDefined x n)
    (h : (¬ ∃ j : ℤ, n = j) ∨ ∃ j : ℤ, k = j) : P.powDefined x k := by
  rcases h with hn | ⟨j, rfl⟩
  · exact T k hx hn
  · exact L.pow.int_defined x j (L.pow.ne_zero _ _ hx)

/-- Use the printed reduction whenever its leading power is defined by the exponent condition. -/
def rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower : CalculusRule := { rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction with
  id := "integration.rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0),
    .defined (.pow (.var "c") (.var "p")),
    .or (.nint (.var "n")) (.int (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")))] }

def rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower.heads : List HeadSemantics := []

theorem rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower_holds_of_laws (L : InterpretationLaws I P)
    (T : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower.conditions rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower.body rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower.result rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower, rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, c2, c3, hC, hL⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨⟨H3, H4⟩, H5⟩⟩ := hF
  have hX := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H5n := L.pow.ne_zero _ _ H5
  have H5v := L.pow_ne H5
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have p2 := L.shift (e := 2 * n) (r := ((P.pow x n)) ^ 2) (2) (0) H1 rfl
      (by ring) (by simp)
  simp only [p2.1, p2.2, and_true, true_and] at H5 H5n H5v H4 H4n H4v ⊢
  have hLead := leading_power_defined L T H1 hL
  have hA := L.pow.ne_zero _ _ hC
  have hAv := L.pow_ne hC
  have p5 := L.shift (e := n + -1) (r := ((P.pow x n) * ((x))⁻¹)) (1) (-1) H1 rfl
      (by ring) (by simp)
  have p11 := L.shift (v := d + e * (P.pow x n)) (e := q + 1) (r := P.pow (d + e * (P.pow x n)) q * (d + e * (P.pow x n))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.shift (v := d + e * (P.pow x n)) (e := q + 1 + -1) (r := P.pow (d + e * (P.pow x n)) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_two_exponent_integer_shift 1 (-1) 1 hLead H1 rfl
    (e := 2 * n * p + -1 * n + 1) (r := P.pow x (2 * n * p) * (P.pow x n)⁻¹ * x) (by ring) (by simp)
  have p10 := L.pow_eq_of_two_exponent_integer_shift 1 (-1) 0 hLead H1 rfl
    (e := 2 * n * p + -1 * n + 1 + -1) (r := P.pow x (2 * n * p) * (P.pow x n)⁻¹) (by ring) (by simp)
  have p15 := L.pow_eq_of_two_exponent_integer_shift 1 (-1) 0 hLead H1 rfl
    (e := 2 * n * p + -1 * n) (r := P.pow x (2 * n * p) * (P.pow x n)⁻¹) (by ring) (by simp)
  simp only [L.pow.pow_two, p2, p5, p9, p10, p11, p12, p15, hC, hA, hAv, hLead, hX, H2, H1, H5, H4, H2v, H2n, H1n, H5n, H4n, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * (P.pow x n)) q = X0 at *
  generalize (P.pow x n) = Z0 at *
  generalize eT0 : d + e * (P.pow x n) = Y0 at *
  generalize eD0 : 2 * n * p + n * q + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower.heads rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower.heads], fun E _ =>
    rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower_holds_of_laws (InterpretationLaws.realWithHeads E) NonintegerPowerImpliesAllPowers.real⟩

theorem rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower.heads rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower.heads], fun E _ =>
    rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower_holds_of_laws (InterpretationLaws.complexWithHeads E) NonintegerPowerImpliesAllPowers.complex⟩

open OSR.Calculus in
/-- `rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPowerWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower.withConstantsOffCut with id := "integration.rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPowerWithConstantsOffCut" }

/-- The heads of `rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPowerWithConstantsOffCut`. -/
noncomputable def rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPowerWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower.heads

theorem rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPowerWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPowerWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPowerWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower.heads]) rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower_holds_off_all_cuts

/-- Use the printed reduction whenever its leading power is defined by the exponent condition. -/
def rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower : CalculusRule := { rubi01_02_03_03Rule039TwoBinomialPowersReduction with
  id := "integration.rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0),
    .defined (.pow (.var "c") (.var "p")),
    .or (.nint (.var "n")) (.int (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")))] }

def rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower.heads : List HeadSemantics := []

theorem rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower_holds_of_laws (L : InterpretationLaws I P)
    (T : NonintegerPowerImpliesAllPowers P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower.conditions rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower.body rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower.result rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower, rubi01_02_03_03Rule039TwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, c2, c3, hC, hL⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩⟩ := hF
  have hX := L.pow_ne H1
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have p2 := L.shift (e := 2 * n) (r := ((P.pow x n)) ^ 2) (2) (0) H1 rfl
      (by ring) (by simp)
  simp only [p2.1, p2.2, and_true, true_and] at H4 H4n H4v H3 H3n H3v ⊢
  have hLead := leading_power_defined L T H1 hL
  have hA := L.pow.ne_zero _ _ hC
  have hAv := L.pow_ne hC
  have p5 := L.shift (e := n + -1) (r := ((P.pow x n) * ((x))⁻¹)) (1) (-1) H1 rfl
      (by ring) (by simp)
  have p11 := L.shift (v := d + e * (P.pow x n)) (e := q + 1) (r := P.pow (d + e * (P.pow x n)) q * (d + e * (P.pow x n))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.shift (v := d + e * (P.pow x n)) (e := q + 1 + -1) (r := P.pow (d + e * (P.pow x n)) q) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p9 := L.pow_eq_of_two_exponent_integer_shift 1 (-1) 1 hLead H1 rfl
    (e := 2 * n * p + -1 * n + 1) (r := P.pow x (2 * n * p) * (P.pow x n)⁻¹ * x) (by ring) (by simp)
  have p10 := L.pow_eq_of_two_exponent_integer_shift 1 (-1) 0 hLead H1 rfl
    (e := 2 * n * p + -1 * n + 1 + -1) (r := P.pow x (2 * n * p) * (P.pow x n)⁻¹) (by ring) (by simp)
  have p15 := L.pow_eq_of_two_exponent_integer_shift 1 (-1) 0 hLead H1 rfl
    (e := 2 * n * p + -1 * n) (r := P.pow x (2 * n * p) * (P.pow x n)⁻¹) (by ring) (by simp)
  simp only [L.pow.pow_two, p2, p5, p9, p10, p11, p12, p15, hC, hA, hAv, hLead, hX, H2, H1, H4, H3, H2v, H2n, H1n, H4n, H3n, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * (P.pow x n)) q = X0 at *
  generalize (P.pow x n) = Z0 at *
  generalize eT0 : d + e * (P.pow x n) = Y0 at *
  generalize eD0 : 2 * n * p + n * q + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower.heads rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower.heads], fun E _ =>
    rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower_holds_of_laws (InterpretationLaws.realWithHeads E) NonintegerPowerImpliesAllPowers.real⟩

theorem rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower.heads rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower.heads], fun E _ =>
    rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower_holds_of_laws (InterpretationLaws.complexWithHeads E) NonintegerPowerImpliesAllPowers.complex⟩

open OSR.Calculus in
/-- `rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPowerWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower.withConstantsOffCut with id := "integration.rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPowerWithConstantsOffCut" }

/-- The heads of `rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPowerWithConstantsOffCut`. -/
noncomputable def rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPowerWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower.heads

theorem rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPowerWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPowerWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPowerWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower.heads]) rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower_holds_off_all_cuts

private def leadingPowerSampleEnv {𝕜 : Type} [Field 𝕜] : String → 𝕜
  | "n" | "p" => 1 / 2
  | "q" => 0
  | _ => 1

private def LeadingPowerSample (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop :=
  (AllConditionsHold I P leadingPowerSampleEnv rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower.conditions ∧
    TermIsDefined I P leadingPowerSampleEnv rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower.body) ∧
  (AllConditionsHold I P leadingPowerSampleEnv rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower.conditions ∧
    TermIsDefined I P leadingPowerSampleEnv rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower.body)

/-- Both rules apply at `n = p = 1/2` and `x = 1`. -/
private theorem leading_power_sample
    (h1 : ∀ p, P.powDefined 1 p) (h2 : ∀ p, P.powDefined 2 p) (h3 : ∀ p, P.powDefined 3 p)
    (hv : ∀ p, P.pow 1 p = 1) : LeadingPowerSample I P := by
  norm_num [LeadingPowerSample, leadingPowerSampleEnv, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, TermIsDefined, DefinedWithPowers, exprValue, evalWithPowers,
    rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReductionDefinedLeadingPower, rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction,
    rubi01_02_03_03Rule039TwoBinomialPowersReductionDefinedLeadingPower, rubi01_02_03_03Rule039TwoBinomialPowersReduction,
    hv, h1, h2, h3]
  exact Or.inl one_half_ne_int

example : LeadingPowerSample FieldInterpretation.real PowerExtension.real := by
  exact leading_power_sample (fun _ => Or.inl (by norm_num))
    (fun _ => Or.inl (by norm_num)) (fun _ => Or.inl (by norm_num)) Real.one_rpow

example : LeadingPowerSample FieldInterpretation.complex PowerExtension.complex := by
  exact leading_power_sample (fun _ => Or.inl (by norm_num [Complex.slitPlane]))
    (fun _ => Or.inl (by norm_num [Complex.slitPlane])) (fun _ => Or.inl (by norm_num [Complex.slitPlane]))
    Complex.one_cpow

end OSR.Rubi
