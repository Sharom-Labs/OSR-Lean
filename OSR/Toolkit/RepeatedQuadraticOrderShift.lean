module

public import OSR.FractionalPower.QuadraticToolkit
public import OSR.Toolkit.AffineQuadraticResonance
public import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.ReductionGivenDerivative

@[expose] public section

/-! # An order shift at a repeated quadratic root

For `Q = a + b*x + c*x²` with a double root, `Q'² = 4cQ`. This identity
makes `2 Q^(p+1) / ((2p+1) Q')` a primitive of `Q^p`. Multiplying it by a
locally differentiable weight gives a reduction in which both residual
terms use `Q^(p+1)`. Only the derivative uses the double-root identity:
no principal power is split into factors.
-/

namespace OSR.Toolkit.RepeatedQuadraticOrderShift

open OSR.Calculus OSR.FractionalPower OSR.Toolkit
open OSR.Toolkit.AffineQuadraticResonance (quadraticValue quadraticSlope)
open OSR.Toolkit.CenteredPowerPrimitive

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The first derivative is nonzero anywhere the repeated quadratic is nonzero. -/
theorem slope_ne_zero {a b c t : 𝕜} (hc : c ≠ 0) (hD : b^2 - 4*a*c = 0)
    (hq : quadraticValue a b c t ≠ 0) : quadraticSlope b c t ≠ 0 := by
  have h : quadraticSlope b c t ^ 2 = 4*c*quadraticValue a b c t := by
    dsimp [quadraticSlope, quadraticValue]
    linear_combination hD
  intro hz
  rw [hz, zero_pow (by decide)] at h
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hc) hq) h.symm

/-- A primitive raising the quadratic order and dividing only by its regular derivative. -/
theorem quadratic_shift (K : PowerDerivativeLaws I P) {a b c p t : 𝕜}
    (hc : c ≠ 0) (hD : b^2 - 4*a*c = 0) (hj : 2*p + 1 ≠ 0)
    (hp : P.powDefined (quadraticValue a b c t) p) :
    HasDerivAt (fun x => (2 / (2*p + 1)) * (P.pow (quadraticValue a b c x) (p+1) / quadraticSlope b c x))
      (P.pow (quadraticValue a b c t) p) t := by
  let Q := quadraticValue a b c
  let S := quadraticSlope b c
  have hQ0 := K.ne_zero _ _ hp
  have hS := slope_ne_zero hc hD hQ0
  have hsq : S t ^ 2 = 4*c*Q t := by
    dsimp [S, Q, quadraticSlope, quadraticValue]
    linear_combination hD
  have hQ : HasDerivAt Q (S t) t := hasDerivAt_trinomial a b c t
  have hS' : HasDerivAt S (2*c) t := by
    simpa [S, quadraticSlope] using ((hasDerivAt_id t).const_mul (2*c)).const_add b
  have hP := K.hasDerivAt_comp (K.defined_add_one hp) hQ
  refine ((hP.div hS' hS).const_mul (2/(2*p+1))).congr_deriv ?_
  change (2 / (2*p+1)) * (((p+1) * P.pow (Q t) (p+1-1) * S t * S t - P.pow (Q t) (p+1) * (2*c)) / (S t ^ 2)) = _
  rw [add_sub_cancel_right, K.pow_add_one p hQ0, mul_assoc ((p+1) * P.pow (Q t) p), ← pow_two, hsq]
  change 2 / (2*p+1) * (((p+1) * P.pow (Q t) p * (4*c*Q t) - P.pow (Q t) p * Q t * (2*c)) / (4*c*Q t)) = P.pow (Q t) p
  have hq : Q t ≠ 0 := hQ0
  generalize Q t = q at hq ⊢
  field_simp [hq, hc, hj]
  ring

/-- The product rule uses the same primitive for any differentiable weight. -/
theorem weighted_quadratic_shift (K : PowerDerivativeLaws I P) {a b c p t w' : 𝕜} {W : 𝕜 → 𝕜}
    (hc : c ≠ 0) (hD : b^2 - 4*a*c = 0) (hj : 2*p + 1 ≠ 0)
    (hp : P.powDefined (quadraticValue a b c t) p) (hW : HasDerivAt W w' t) :
    HasDerivAt (fun x => W x * ((2 / (2*p + 1)) * (P.pow (quadraticValue a b c x) (p+1) / quadraticSlope b c x)))
      (W t * P.pow (quadraticValue a b c t) p +
        w' * ((2 / (2*p + 1)) * (P.pow (quadraticValue a b c t) (p+1) / quadraticSlope b c t))) t := by
  exact (hW.fun_mul (quadratic_shift K hc hD hj hp)).congr_deriv (add_comm _ _)

abbrev rate := add (mul (z 2) p) (z 1)
abbrev slope := add b (mul (mul (z 2) c) x)
abbrev shiftedFactor := mul (mul (z 2) (.pow rate (z (-1))))
  (mul (.pow quad (add p (z 1))) (.pow slope (z (-1))))
abbrev shiftedResult (W : Expr) := add (mul W shiftedFactor) (mul (z (-1)) (v "I1"))
abbrev shiftedResidual (D : Expr) := mul D shiftedFactor

/-- Lift the weighted derivative identity to an expression reduction. The
source expression is not reassociated or replaced; its weight is identified
pointwise by the caller's proof. -/
theorem weighted_reduction (L : InterpretationLaws I P) {cs : List Condition} {F W D : Expr}
    (hW : containsNoIntegral ["I1"] W = true)
    (hc : ∀ env : String → 𝕜, AllConditionsHold I P env cs →
      env "c" ≠ 0 ∧ env "b"^2 - 4*env "a"*env "c" = 0 ∧ 2*env "p" + 1 ≠ 0)
    (hF : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      TermIsDefined I P (Function.update env "x" t) F →
        TermIsDefined I P (Function.update env "x" t) W ∧
        TermIsDefined I P (Function.update env "x" t) D ∧
        P.powDefined (quadraticValue (env "a") (env "b") (env "c") t) (env "p") ∧
        exprValue I P (Function.update env "x" t) F = exprValue I P (Function.update env "x" t) W *
          P.pow (quadraticValue (env "a") (env "b") (env "c") t) (env "p") ∧
        HasDerivAt (fun u => exprValue I P (Function.update env "x" u) W)
          (exprValue I P (Function.update env "x" t) D) t) :
    ReductionHoldsForAllExponents I P "x" cs F (shiftedResult W) [("I1", shiftedResidual D)] := by
  refine L.reduction_holds_of_given_derivative (by refine ⟨by decide, ?_, by decide⟩; simpa [containsNoIntegral, Expr.varList] using hW) fun env ht t hs => ?_
  obtain ⟨hc, hd, hj⟩ := hc env ht
  obtain ⟨hw, hd', hp, hval, hderiv⟩ := hF env ht t hs
  have hS := slope_ne_zero hc hd (L.pow.ne_zero _ _ hp)
  have hP := L.pow.defined_add_one hp
  have hShift : TermIsDefined I P (Function.update env "x" t) shiftedFactor := by
    simp [TermIsDefined, Expr.closed, exprValue, Function.update, quadraticValue, quadraticSlope] at hP ⊢
    exact ⟨hj, hP, hS⟩
  have h := weighted_quadratic_shift L.pow hc hd hj hp hderiv
  let A' := exprValue I P (Function.update env "x" t) W *
      P.pow (quadraticValue (env "a") (env "b") (env "c") t) (env "p") +
      exprValue I P (Function.update env "x" t) D *
      (2 / (2 * env "p" + 1) * (P.pow (quadraticValue (env "a") (env "b") (env "c") t) (env "p" + 1) /
        quadraticSlope (env "b") (env "c") t))
  refine ⟨A', ?_, ?_, ⟨⟨hw, hShift⟩, trivial, ⟨hd', hShift⟩⟩, ?_⟩
  · simpa only [A', exprValue, Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
      Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
      Function.update_of_ne (by decide : "p" ≠ "x"), Int.cast_ofNat, Int.cast_one, Int.cast_neg,
      zpow_neg_one, zpow_ofNat, quadraticValue, quadraticSlope, div_eq_mul_inv] using h
  · simpa [exprValue] using hasDerivAt_const t (-1 : 𝕜)
  · dsimp only [A']
    rw [hval]
    simp [exprValue, Function.update, quadraticValue, quadraticSlope, div_eq_mul_inv]

end OSR.Toolkit.RepeatedQuadraticOrderShift
