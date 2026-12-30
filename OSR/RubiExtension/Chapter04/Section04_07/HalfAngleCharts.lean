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

end Derivatives

end OSR.RubiExtension
