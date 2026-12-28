module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules007To012AndUnreleasedRule015
import Mathlib.Data.String.Basic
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
open Filter Topology in
theorem rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder_holds_complex :
    rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder.heads .complex := by
  refine ⟨rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder_holds_off_all_cuts.1, fun E _ =>
    ⟨fun h => absurd rfl h, (fun _ _ _ _ _ h => by cases h), ?_⟩⟩
  intro env hc t hF
  have hk := hc (.int (.var "p")) (by exact List.mem_cons_self) |>.2
  obtain ⟨k, hk⟩ := hk
  have hk : env "p" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hk
  have hc0 := hc (.ne (.var "c") (.int 0)) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) |>.2.2
  have hc0 : env "c" ≠ 0 := by simpa [evalWithPowers] using hc0
  let a := env "a"; let b := env "b"; let c := env "c"
  let r := ComplexFunctions.sqrt (b ^ 2 + -1 * 4 * a * c)
  let q (x : ℂ) := a + b * x + c * x ^ 2
  let u (x : ℂ) := b * 2⁻¹ + -1 * r * 2⁻¹ + c * x
  let v (x : ℂ) := b * 2⁻¹ + r * 2⁻¹ + c * x
  have hs : r ^ 2 = b ^ 2 + -1 * 4 * a * c := by simp [r, ComplexFunctions.sqrt]
  have he (x : ℂ) : u x * v x = c * q x := by
    dsimp only [u, v, q]
    linear_combination -(1 / 4 : ℂ) * hs
  have hq : ∀ᶠ x in 𝓝 t, q x ≠ 0 := hF.mono fun x hx => by
    have hx' := hx.2.2
    simp only [rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder, rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients, undefinedAtZerosOf, undefinedOnBranchCutsOf, HasValueOffCuts, evalWithPowers, Expr.closed, hk,
      Function.update_self, Function.update_of_ne (by decide : "p" ≠ "x"),
      Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
      Function.update_of_ne (by decide : "c" ≠ "x"), false_and, false_or,
      PowerExtension.complexWithHeads, Complex.cpow_natCast, Int.cast_ofNat] at hx'
    simp [Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles] at hx'
    have hd : q x ∈ Complex.slitPlane ∨ q x ≠ 0 := hx'
    exact hd.elim Complex.slitPlane_ne_zero id
  have huv : ∀ᶠ x in 𝓝 t, u x ≠ 0 ∧ v x ≠ 0 := hq.mono fun x hx =>
    mul_ne_zero_iff.1 (he x ▸ (show c * q x ≠ 0 from mul_ne_zero hc0 hx))
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain rfl := List.mem_singleton.1 hi
    filter_upwards [huv] with x hx
    simp [rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder, rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients, HasValueOffCuts,
      evalWithPowers, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      PrincipalDomain.complex, PowerExtension.complexWithHeads, intValue?_eq_some_iff, hk, hx.1, hx.2, u, v, c, a, b, r]
    exact ⟨.inr (by simpa [u, r, a, b, c, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      Complex.cpow_neg_one] using hx.1), .inr (by simpa [v, r, a, b, c, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation, Complex.cpow_neg_one] using hx.2)⟩
  · intro Φ hΦ
    have h := hΦ _ (List.mem_singleton.2 rfl)
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · simp [rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder, rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients, HasValueOffCuts,
        evalWithPowers, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
        PrincipalDomain.complex, PowerExtension.complexWithHeads, intValue?_eq_some_iff, hk, hc0,
        assignmentWithIntegralValues, Complex.cpow_intCast, zpow_ne_zero]
    · have h : HasDerivAt (Φ "I1") (u t ^ (k : ℂ) * v t ^ (k : ℂ)) t := by
        simpa [evalWithPowers, rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder, rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
          PowerExtension.complexWithHeads, Complex.cpow_neg_one, Complex.cpow_natCast, hk, u, v, a, b, c, r] using h
      have h' := h.const_mul ((c ^ k)⁻¹)
      rw [Complex.cpow_intCast, Complex.cpow_intCast, ← mul_zpow, he, mul_zpow, ← mul_assoc,
        inv_mul_cancel₀ (zpow_ne_zero _ hc0), one_mul] at h'
      simpa [rubi01_02_01_01Rule012QuadraticPowerRewritingIntegralOrder, rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients, undefinedAtZerosOf, undefinedOnBranchCutsOf,
        evalWithPowers, assignmentWithIntegralValues, PowerExtension.complexWithHeads, hk, q, c, a, b,
        Complex.cpow_intCast, Complex.cpow_natCast, Complex.cpow_neg_one] using h'
