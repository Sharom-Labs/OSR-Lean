module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules007To012AndUnreleasedRule015
import OSR.Toolkit.DefinedCondition

@[expose] public noncomputable section

/-! # Factor a quadratic at every integer order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Only the leading coefficient and the discriminant root matter to the factorization. -/
def rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder : CalculusRule :=
  { rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients with
    id := "integration.rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder"
    conditions := [.int (.var "p"), .ne (.var "c") (.int 0),
      .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
    description := "Factor the quadratic at integral order, including order zero" }

def rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder.heads : List HeadSemantics := []

private theorem quadratic_factorization_int {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let r := rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder,
    rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients, AllConditionsHold, ConditionHolds,
    DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k, rfl⟩, hc, -⟩ := hc
  have hr : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by tauto
  let r := I.root (b ^ 2 + -1 * 4 * a * c) 2
  let q := a + b * x + c * x ^ 2
  let u := b * 2⁻¹ + -1 * r * 2⁻¹ + c * x
  let v := b * 2⁻¹ + r * 2⁻¹ + c * x
  have hs : r ^ 2 = b ^ 2 + -1 * 4 * a * c := L.root_sq _ hr
  have he : u * v = c * q := by
    dsimp only [u, v, q]
    linear_combination - (1 / 4 : 𝕜) * hs
  have hn := mul_ne_zero hc (L.pow.ne_zero _ _ hF)
  have huv : u ≠ 0 ∧ v ≠ 0 := mul_ne_zero_iff.mp (he ▸ (show c * q ≠ 0 from hn))
  refine ⟨⟨⟨hr, L.pow.int_defined _ k huv.1⟩, hr, L.pow.int_defined _ k huv.2⟩,
    ⟨L.pow.int_defined _ k hc, ?_⟩, ?_⟩
  · rw [L.pow.pow_int]; exact zpow_ne_zero _ hc
  · rw [one_mul]
    change (P.pow c k)⁻¹ * (P.pow u k * P.pow v k) = P.pow q k
    rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, ← mul_zpow, he, mul_zpow]
    rw [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hc), one_mul]

theorem rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder_holds_real :
    rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder.HoldsForAllExponentsWithHeads
      rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder.heads],
    fun E _ => quadratic_factorization_int (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder_holds_off_all_cuts :
    rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder.HoldsOffAllCutsWithHeads
      rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder.heads .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder.heads],
    fun E _ => quadratic_factorization_int (InterpretationLaws.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
@[expose]
def rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrderWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder.withConstantsOffCut with id := "integration.rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrderWithConstantsOffCut" }

/-- The heads of `rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrderWithConstantsOffCut`. -/
@[expose]
noncomputable def rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrderWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder.heads

theorem rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrderWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrderWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrderWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder.heads]) rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder_holds_off_all_cuts

def quadraticFactorizationSample (k : String) : ℂ := if k = "c" ∨ k = "x" then 1 else 0

theorem rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder_instance :
    let r := rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex quadraticFactorizationSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex quadraticFactorizationSample r.body := by
  norm_num [rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder, rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients,
    quadraticFactorizationSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

end OSR.Rubi
