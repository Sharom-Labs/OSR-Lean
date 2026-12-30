module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # A quadratic denominator sharing the second powered affine factor

Replace the quadratic by its polynomial quotient before shifting the
order of the affine factor. No power is split across two bases, and the
quotient has no zeros where the source denominator has a value. If the
second factor is stationary, pull out its unchanged principal power.
-/

namespace OSR.Toolkit.SecondAffineQuadraticCancellation

open OSR.Calculus OSR.FractionalPower

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev sqE (affineBase : Expr) := Expr.pow affineBase (z 2)
abbrev inv (affineBase : Expr) := Expr.pow affineBase (z (-1))
abbrev neg (affineBase : Expr) := mul (z (-1)) affineBase
abbrev x := v "x"
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev f := v "f"
abbrev g := v "g"
abbrev n := v "n"
abbrev otherWeight := Expr.pow (add (v "d") (mul (v "e") x)) (v "m")
abbrev affineBase := add f (mul g x)
abbrev quadraticBase (full : Bool) := add (if full then add a (mul b x) else a) (mul c (sqE x))
abbrev cancelledFactor (full : Bool) := add (mul (mul c g) x) (if full then add (mul b g) (neg (mul c f)) else neg (mul c f))
abbrev resultant (full : Bool) := add (if full then add (mul c (sqE f)) (neg (mul (mul b f) g)) else mul c (sqE f)) (mul a (sqE g))
abbrev source (full : Bool) := mul (mul otherWeight (.pow affineBase n)) (inv (quadraticBase full))
abbrev movingTests (full : Bool) := [Condition.ne g (z 0), .eq (resultant full) (z 0)]
abbrev movingResidual (full : Bool) := mul (mul otherWeight (.pow affineBase (add n (z (-1))))) (inv (cancelledFactor full))
abbrev movingResult := mul (sqE g) (v "I1")
abbrev stationaryTests := [Condition.eq g (z 0)]
abbrev stationaryResidual (full : Bool) := mul otherWeight (inv (quadraticBase full))
abbrev stationaryResult := mul (.pow f n) (v "I1")

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

/-- Polynomial division with the coefficients cleared, uniform in the quadratic degree. -/
theorem division (a b c f g t : K) :
    g^2*(a+b*t+c*t^2) = (f+g*t)*(c*g*t+(b*g-c*f)) + (c*f^2-b*f*g+a*g^2) := by ring

/-- A vanishing resultant replaces the denominator by its linear quotient. -/
theorem moving (L : InterpretationLaws I P) (full : Bool) :
    ReductionHoldsForAllExponents I P "x" (movingTests full) (source full) movingResult [("I1", movingResidual full)] := by
  refine L.reductionHolds_of_linear_combination (by cases full <;> decide) fun env hc t ht => ?_
  let ρ := Function.update env "x" t
  let b₀ := if full then env "b" else 0
  let Q₀ := env "a"+b₀*t+env "c"*t^2
  let B₀ := env "f"+env "g"*t
  let H₀ := env "c"*env "g"*t + (b₀*env "g"-env "c"*env "f")
  have hQ : exprValue I P ρ (quadraticBase full) = Q₀ := by
    cases full <;> simp [quadraticBase, v, z, x, a, b, c, add, mul, sqE, exprValue, Function.update, ρ, b₀, Q₀]
  have hH : exprValue I P ρ (cancelledFactor full) = H₀ := by
    cases full <;> simp [cancelledFactor, v, z, x, b, c, f, g, add, mul, neg, exprValue, Function.update, ρ, b₀, H₀, sub_eq_add_neg]
  have hB : exprValue I P ρ affineBase = B₀ := by simp [affineBase, add, mul, f, g, x, v, exprValue, ρ, B₀, Function.update]
  have hcd : env "g" ≠ 0 ∧ env "c"*env "f"^2 - b₀*env "f"*env "g"+env "a"*env "g"^2 = 0 := by
    cases full <;> simpa [movingTests, b₀, resultant, f, g, a, b, c, sqE, add, mul, neg, v, z, AllConditionsHold,
      ConditionHolds, TermIsDefined, exprValue, sub_eq_add_neg, mul_assoc] using hc
  have hh : TermIsDefined I P ρ (cancelledFactor full) := by cases full <;> simp [cancelledFactor, b, c, f, g, x, neg, add, mul, v, z, TermIsDefined]
  change (TermIsDefined I P ρ otherWeight ∧ TermIsDefined I P ρ (.pow affineBase n)) ∧
    TermIsDefined I P ρ (inv (quadraticBase full)) at ht
  have hp : P.powDefined B₀ (env "n") := by
    simpa [TermIsDefined, affineBase, n, v, add, mul, f, g, x, Expr.closed, exprValue, ρ, B₀, Function.update] using ht.1.2
  have hq0 : Q₀ ≠ 0 := by
    have h : TermIsDefined I P ρ (quadraticBase full) ∧ ((-1 : ℤ) < 0 → exprValue I P ρ (quadraticBase full) ≠ 0) := ht.2
    rw [← hQ]
    exact h.2 (by decide)
  have hsrc := And.intro (And.intro ht.1.1 hp) hq0
  have heq : env "g"^2*Q₀ = B₀*H₀ := by
    simpa [Q₀, B₀, H₀, hcd.2] using division (env "a") b₀ (env "c") (env "f") (env "g") t
  have hg2 := pow_ne_zero 2 hcd.1
  have hprod : B₀*H₀ ≠ 0 := heq ▸ mul_ne_zero hg2 hsrc.2
  have hs := L.shift 1 (-1) hsrc.1.2 (v := B₀) (e := env "n" + -1)
    (r := P.pow B₀ (env "n") * B₀⁻¹) rfl (by push_cast; ring) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have hPow : TermIsDefined I P ρ (.pow affineBase (add n (z (-1)))) := by
      simp [TermIsDefined, Expr.closed, n, v, add, z, exprValue, hB, hs.1, ρ, Function.update, B₀]
    exact ⟨⟨⟨ht.1.1, hPow⟩, ⟨hh, fun _ => hH ▸ right_ne_zero_of_mul hprod⟩⟩, trivial⟩
  · simp [movingResult, sqE, mul, g, z, v, TermIsDefined]
  · have hv : env "g"^2 * (B₀⁻¹ * H₀⁻¹) = Q₀⁻¹ := by
      calc
        _ = env "g"^2 * (B₀*H₀)⁻¹ := by rw [mul_inv_rev, mul_comm B₀⁻¹ H₀⁻¹]
        _ = Q₀⁻¹ := by rw [← heq, mul_inv_rev]; field_simp [hcd.1]
    have hval : exprValue I P ρ (.pow affineBase (add n (z (-1)))) = P.pow B₀ (env "n") * B₀⁻¹ := by
      simpa [exprValue, add, n, z, v, hB, ρ, Function.update] using hs.2
    change env "g" ^ (2 : ℤ) * ((exprValue I P ρ otherWeight * exprValue I P ρ (.pow affineBase (add n (z (-1))))) *
      exprValue I P ρ (cancelledFactor full) ^ (-1 : ℤ)) =
      (exprValue I P ρ otherWeight * P.pow (exprValue I P ρ affineBase) (env "n")) * exprValue I P ρ (quadraticBase full) ^ (-1 : ℤ)
    rw [hval, hH, hQ, hB, zpow_ofNat, zpow_neg_one, zpow_neg_one, ← hv]
    ring

/-- Pull the original power of the stationary second factor outside. -/
theorem stationary (L : InterpretationLaws I P) (full : Bool) :
    ReductionHoldsForAllExponents I P "x" stationaryTests (source full) stationaryResult [("I1", stationaryResidual full)] := by
  refine L.reductionHolds_of_linear_combination (by cases full <;> decide) fun env hc t ht => ?_
  have hg : env "g" = 0 := by simpa [stationaryTests, g, v, z, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  let ρ := Function.update env "x" t
  change (TermIsDefined I P ρ otherWeight ∧ TermIsDefined I P ρ (.pow affineBase n)) ∧
    TermIsDefined I P ρ (inv (quadraticBase full)) at ht
  have hp : P.powDefined (env "f") (env "n") := by
    simpa [affineBase, f, g, x, n, add, mul, v, Expr.closed, exprValue, TermIsDefined, ρ, Function.update, hg] using ht.1.2
  refine ⟨⟨⟨ht.1.1, ht.2⟩, trivial⟩, ?_, ?_⟩
  · simpa [stationaryResult, stationaryResidual, mul, f, n, v, TermIsDefined, Expr.closed,
      exprValue, assignmentWithIntegrals] using hp
  · simp [stationaryResult, stationaryResidual, source, stationaryTests, assignmentWithIntegrals, exprValue,
      mul, add, affineBase, f, g, n, x, v, Function.update, hg]
    ring

end OSR.Toolkit.SecondAffineQuadraticCancellation
