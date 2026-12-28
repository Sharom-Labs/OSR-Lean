module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedLocallyConstantFactor
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Combining an affine and a quadratic base into a cubic

Let `U = d + e*x` and `Q = a + b*x + c*x²`. The two balances cancel the
coefficients of `x` and `x²` in `U*Q`, leaving `a*d + c*e*x³`.
Neither balance is a discriminant test. The proof works with the cubic as
printed; it does not normalize by a coefficient that can vanish.

The new integrand has the order `m-p` on `U` and the order `p` on `U*Q`.
The outside quotient uses the same product at the shifted order `p-k(p)`.
If `p` is integral, requiring integral `k(p)` keeps the shifted order
integral, so negative source bases are allowed. Otherwise the rule uses
a noninteger source order on `U` to force that base positive, and the
source power on `Q` forces it positive as well. The quotient then equals
one throughout the source domain.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Only the two coefficient cancellations and the branches of the shifted powers are needed. -/
def rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingOnRealDomain : CalculusRule := { rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingOnRealDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:86"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "b") (.var "e"))) (.int 0),
    .defined (.fn "k" (.args [(.var "p")])),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.var "p")),
    .or (.int (.var "p")) (.nint (.var "m"))] }

def rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingOnRealDomain.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingOnRealDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingOnRealDomain.heads
      rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingOnRealDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingOnRealDomain.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewritingOnRealDomain,
    rubi01_02_01_02Rule059LinearPowerTimesQuadraticPowerRewriting, AllConditionsHold,
    ConditionHolds, ConditionHoldsWithPowers, DefinedWithPowers, TermIsDefined, exprValue,
    AllIntegrandsDefined, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const,
    forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil,
    evalWithPowers, evalArgumentsWithPowers] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, true_and, and_true,
    Real.rpow_natCast] at hc ⊢
  obtain ⟨h₁, h₂, hk, hshift, hbranch⟩ := hc
  refine ⟨1, .of_forall fun x ⟨hU, hQ⟩ => ?_⟩
  let U := d + e*x
  let Q := a + b*x + c*x^2
  let r := p + -1*k
  let s := m + -1*p
  have hUn := ne_zero_of_rpow_defined hU
  have hQn := ne_zero_of_rpow_defined hQ
  have eqZ : a*d + c*e*x^3 = U*Q := by
    dsimp [U, Q]
    linear_combination -x*h₁ - x^2*h₂
  have domains : (0 < U ∨ U ≠ 0 ∧ ∃ j : ℤ, p = j) ∧
      (0 < U ∨ U ≠ 0 ∧ ∃ j : ℤ, s = j) ∧
      (0 < U ∨ U ≠ 0 ∧ ∃ j : ℤ, r = j) ∧
      (0 < Q ∨ Q ≠ 0 ∧ ∃ j : ℤ, r = j) := by
    by_cases hp : ∃ j : ℤ, p = j
    · obtain ⟨j, hj⟩ := hp
      obtain ⟨_, l, hl⟩ := hshift.resolve_right (fun h => h ⟨j,hj⟩)
      have hr : ∃ v : ℤ, r = v := ⟨j-l, by dsimp [r]; rw [hj, hl]; push_cast; ring⟩
      have hs : 0 < U ∨ U ≠ 0 ∧ ∃ v : ℤ, s = v := hU.imp id fun ⟨hn,v,hv⟩ =>
        ⟨hn, v-j, by dsimp [s]; rw [hj,hv]; push_cast; ring⟩
      exact ⟨.inr ⟨hUn,j,hj⟩,hs,.inr ⟨hUn,hr⟩,.inr ⟨hQn,hr⟩⟩
    · have hUp := RealRule.pos_of_not_int (hbranch.resolve_left (fun h => hp h)) hU
      have hQp := RealRule.pos_of_not_int hp hQ
      exact ⟨.inl hUp,.inl hUp,.inl hUp,.inl hQp⟩
  obtain ⟨hp,hs,hr,hqr⟩ := domains
  obtain ⟨hZp, vZp⟩ := RealRule.mul_rpow hp hQ
  obtain ⟨hZr, vZr⟩ := RealRule.mul_rpow hr hqr
  have hm := (rpow_add_of_defined hs hp).2
  rw [show s+p = m by dsimp [s]; ring] at hm
  have hden := rpow_ne_zero_of_defined hZr
  rw [eqZ]
  refine ⟨⟨hs,hZp⟩, ⟨⟨⟨hk,hr⟩,⟨hk,hqr⟩⟩,⟨hk,hZr⟩,hden⟩, ?_, ?_⟩
  · change U^r * Q^r * ((U*Q)^r)⁻¹ = 1
    rw [← vZr, mul_inv_cancel₀ hden]
  · rw [one_mul]
    change U^s * (U*Q)^p = U^m * Q^p
    rw [vZp, ←mul_assoc, ←hm]

end OSR.Rubi
