module

public import OSR.RubiExtension.Chapter04.Section04_07.AnglePairs
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Complementary rational half-angle charts

The formulas apply to circular and hyperbolic functions over both fields.
They are local: the chart is chosen at the point, not imposed on the source.
-/

namespace OSR.RubiExtension

variable {K : Type} [Field K] [CharZero K]

/-- At any angle, at least one of the two chart divisors is nonzero. -/
theorem halfAngleChart_exists (C : K) : ∃ ε : K, ε ^ 2 = 1 ∧ 1 + ε * C ≠ 0 := by
  by_cases h : 1 + C = 0
  · refine ⟨-1, by simp, fun hn => ?_⟩
    have e : (2 : K) = 0 := by linear_combination h + hn
    exact two_ne_zero e
  · exact ⟨1, by simp, by simpa using h⟩

/-- Rational values on either chart. The chart itself introduces no pole:
`1 + k*t^2 = 2/(1+ε*C)`. -/
theorem halfAngleValues (S C k ε : K) (hu : C^2 + k*S^2 = 1) (hε : ε^2 = 1)
    (hd : 1+ε*C ≠ 0) :
    let t := S/(1+ε*C)
    let Q := 1+k*t^2
    Q = 2/(1+ε*C) ∧ Q ≠ 0 ∧ S = 2*t/Q ∧ C = ε*(1-k*t^2)/Q := by
  intro t Q
  have hQ : Q = 2/(1+ε*C) := by
    dsimp only [Q, t]
    field_simp
    linear_combination hu + C^2*hε
  refine ⟨hQ, hQ ▸ div_ne_zero two_ne_zero hd, ?_, ?_⟩
  · rw [hQ]
    dsimp only [t]
    field_simp
  · rw [hQ]
    dsimp only [t]
    have hU : (1+ε*C)^2 - k*S^2 = (2*ε*C)*(1+ε*C) := by
      linear_combination -hu - C^2*hε
    generalize 1+ε*C = U at *
    have hN : 1 - k*(S/U)^2 = (2*ε*C)/U := by
      rw [div_pow]
      field_simp
      linear_combination hU
    rw [hN]
    field_simp
    linear_combination -C*hε

section Derivatives

open Filter Topology

variable {F : Type} [NontriviallyNormedField F] [CharZero F]

/-- The derivative of the chosen half-angle coordinate for an affine angle. -/
theorem AnglePair.hasDerivAt_halfAngle (P : AnglePair F)
    (hS : ∀ z, HasDerivAt P.S (P.C z) z)
    (hC : ∀ z, HasDerivAt P.C (-P.k * P.S z) z)
    (a b x ε : F) (hε : ε^2 = 1) (hd : 1+ε*P.C (a+b*x) ≠ 0) :
    let t := fun v => P.S (a+b*v)/(1+ε*P.C (a+b*v))
    HasDerivAt t (ε * b * (1+P.k*(t x)^2) / 2) x := by
  intro t
  have hlin : HasDerivAt (fun v => a+b*v) b x := by
    simpa using ((hasDerivAt_id x).const_mul b).const_add a
  have h := ((hS (a+b*x)).comp x hlin).div
    ((((hC (a+b*x)).comp x hlin).const_mul ε).const_add 1) hd
  obtain ⟨hQ, -, -, -⟩ := halfAngleValues _ _ P.k ε (P.unit (a+b*x)) hε hd
  rw [show (1+P.k*(t x)^2) = 2/(1+ε*P.C (a+b*x)) from hQ]
  convert h using 1
  · rfl
  · simp only [Function.comp_apply]
    have hu := P.unit (a+b*x)

    generalize P.C (a+b*x) = C at *
    generalize P.S (a+b*x) = S at *
    calc
      _ = ε*b*(1+ε*C)/(1+ε*C)^2 := by
        generalize 1+ε*C = U at *
        field_simp
      _ = _ := by
        congr 1
        linear_combination -ε*b*hu + b*C*hε

/-- The rational fallback changes variables on a neighborhood of the
requested point. A zero of a positive power requires no extra exclusion;
the chart denominator and the Jacobian are nonzero at the source point. -/
theorem AnglePair.halfAngleResidual (P : AnglePair F)
    (hS : ∀ z, HasDerivAt P.S (P.C z) z)
    (hC : ∀ z, HasDerivAt P.C (-P.k * P.S z) z)
    (a b x ε : F) (hb : b ≠ 0) (hε : ε^2 = 1) (hd : 1+ε*P.C (a+b*x) ≠ 0) (m n : ℤ) :
    let t := fun y => P.S (a+b*y)/(1+ε*P.C (a+b*y))
    let Q := fun z : F => 1+P.k*z^2
    let jac := fun z => ε*b*Q z/2
    let R := fun z => (2*z/Q z)^m * (ε*(1-P.k*z^2)/Q z)^n / jac z
    ∀ᶠ y in 𝓝 x, HasDerivAt t (jac (t y)) y ∧ jac (t y) ≠ 0 ∧
      R (t y) * jac (t y) = P.S (a+b*y)^m * P.C (a+b*y)^n := by
  intro t Q jac R
  have lin : HasDerivAt (fun y => a+b*y) b x := by
    simpa using ((hasDerivAt_id x).const_mul b).const_add a
  have hc := (((hC (a+b*x)).comp x lin).const_mul ε).const_add 1
  filter_upwards [hc.continuousAt.eventually_ne hd] with y hy
  obtain ⟨_, hq, hs, hcos⟩ := halfAngleValues _ _ P.k ε (P.unit (a+b*y)) hε hy
  have he : ε ≠ 0 := fun h => by simp [h] at hε
  have hj : jac (t y) ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero he hb) hq) two_ne_zero
  refine ⟨P.hasDerivAt_halfAngle hS hC a b y ε hε hy, hj, ?_⟩
  change (2*(t y)/Q (t y))^m * (ε*(1-P.k*(t y)^2)/Q (t y))^n / jac (t y) * jac (t y) = _
  rw [div_mul_cancel₀ _ hj, ← hs, ← hcos]

end Derivatives

end OSR.RubiExtension
