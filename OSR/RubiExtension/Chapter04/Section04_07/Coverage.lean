module

public import OSR.RubiExtension.Chapter04.Section04_07.OneAngleIntegrals
public import OSR.RubiExtension.Chapter04.Section04_07.TwoAngleNormalization
public import OSR.RubiExtension.Chapter04.Section04_07.TwoDenominatorIntegrals
import Mathlib.Analysis.Calculus.Deriv.Mul -- shake: keep (derivative method notation)

@[expose] public section

/-! # Coverage of products of two equal- or opposite-slope affine angles

The source domain is tested before reflection and quotient normalization.
Every primitive works on a neighborhood of the requested point, not just on
a dense open subset. All reductions, including one-angle dispatch, terminate.
-/

namespace OSR.RubiExtension

open Filter Topology

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

omit [CharZero K] in
private theorem as_ordered (P : AnglePair K) (m n : ℤ) (z : K)
    (h : 0 ≤ m ∨ 0 ≤ n) (hm : PowerRegular (P.S z) m) (hn : PowerRegular (P.C z) n) :
    ∃ (f : AngleBase) (j : ℤ) (p : ℕ), PowerRegular (P.base f z) j ∧
      ∀ y, P.pairedPower m n y = P.orderedPower f j p y := by
  rcases h with h | h
  · lift m to ℕ using h
    exact ⟨.cosine, n, m, hn, fun y => by
      simp [AnglePair.pairedPower, AnglePair.orderedPower, AnglePair.base, AngleBase.other, mul_comm]⟩
  · lift n to ℕ using h
    exact ⟨.sine, m, n, hm, fun y => by
      simp [AnglePair.pairedPower, AnglePair.orderedPower, AnglePair.base, AngleBase.other]⟩

private theorem equal_slope {P : AnglePair K} (A : AngleCalculus P) (a b c x : K) (hb : b ≠ 0)
    (m n r s : ℤ) (hmn : 0 ≤ m ∨ 0 ≤ n) (hrs : 0 ≤ r ∨ 0 ≤ s)
    (hm : PowerRegular (P.S (a+b*x)) m) (hn : PowerRegular (P.C (a+b*x)) n)
    (hr : PowerRegular (P.S (c+b*x)) r) (hs : PowerRegular (P.C (c+b*x)) s) :
    LocalPrimitive (fun y => P.pairedPower m n (a+b*y) * P.pairedPower r s (c+b*y)) x := by
  obtain ⟨f, j, p, h, e⟩ := as_ordered P m n (a+b*x) hmn hm hn
  obtain ⟨g, k, q, h', e'⟩ := as_ordered P r s (c+b*x) hrs hr hs
  exact (A.integrate_two_ordered f g a b c x hb j k p q h h').congr
    (Eventually.of_forall fun y => by simp only [e, e'])

/-- Coverage for a circular or hyperbolic pair. `HeadRegular` tests the original
quotient or reciprocal's denominator, and `PowerRegular` tests nonvanishing
only for a negative exponent. The conclusion gives one function that works
at every point of a neighborhood of `x`. -/
theorem AngleCalculus.two_angles {P : AnglePair K} (A : AngleCalculus P) (f g : AngleHead)
    (a b c d x : K) (m n : ℤ) (hslope : d = b ∨ d = -b)
    (hsrc : ∀ᶠ y in 𝓝 x, P.HeadRegular f (a+b*y) ∧ P.HeadRegular g (c+d*y) ∧
      PowerRegular (P.head f (a+b*y)) m ∧ PowerRegular (P.head g (c+d*y)) n) :
    ∃ F : K → K, ∀ᶠ y in 𝓝 x, HasDerivAt F (P.head f (a+b*y)^m * P.head g (c+d*y)^n) y := by
  by_cases hb : b = 0
  · have hd : d = 0 := hslope.elim (fun e => e.trans hb) (fun e => by simpa [hb] using e)
    refine ⟨fun y => (P.head f a^m * P.head g c^n) * y, Eventually.of_forall fun y => ?_⟩
    simpa only [hb, hd, zero_mul, add_zero, mul_one, id_eq] using (hasDerivAt_id y).const_mul (P.head f a^m * P.head g c^n)
  let L := f.orders m
  let R := g.orders n
  have hnorm : ∀ᶠ y in 𝓝 x, (PowerRegular (P.S (a+b*y)) L.1 ∧ PowerRegular (P.C (a+b*y)) L.2 ∧
      P.head f (a+b*y)^m = P.pairedPower L.1 L.2 (a+b*y)) ∧
      (PowerRegular (P.S (c+d*y)) R.1 ∧ PowerRegular (P.C (c+d*y)) R.2 ∧
      P.head g (c+d*y)^n = P.pairedPower R.1 R.2 (c+d*y)) := hsrc.mono fun y hy =>
    ⟨P.head_normal_form f _ m hy.1 hy.2.2.1, P.head_normal_form g _ n hy.2.1 hy.2.2.2⟩
  have h := hnorm.self_of_nhds
  rcases hslope with hd | hd
  · subst d
    refine (equal_slope A a b c x hb L.1 L.2 R.1 R.2 (f.nonnegative_order m) (g.nonnegative_order n)
      h.1.1 h.1.2.1 h.2.1 h.2.2.1).congr (hnorm.mono fun y hy => ?_)
    simp only [hy.1.2.2, hy.2.2.2]
  · have eh (y : K) : c+d*y = -(-c+b*y) := by rw [hd]; ring
    have hr : PowerRegular (P.S (-c+b*x)) R.1 := by
      rw [eh x, P.sneg] at h
      exact h.2.1.imp_left (fun hn hz => hn (by rw [hz, neg_zero]))
    have hs : PowerRegular (P.C (-c+b*x)) R.2 := by rw [eh x, P.cneg] at h; exact h.2.2.1
    have ht := equal_slope A a b (-c) x hb L.1 L.2 R.1 R.2 (f.nonnegative_order m) (g.nonnegative_order n)
      h.1.1 h.1.2.1 hr hs
    refine (ht.const_mul ((-1 : K)^R.1)).congr (hnorm.mono fun y hy => ?_)
    simp only [hy.1.2.2, hy.2.2.2]
    rw [eh y, P.reflect]
    ring

/-- Products of powers of real sine, cosine, tangent, cotangent, secant and
cosecant of `a+b*x` and `c+d*x`. Every integer order and both slope signs are
covered, at every neighborhood where the original heads and powers exist. -/
theorem two_angle_circular_real (f g : AngleHead) (a b c d x : ℝ) (m n : ℤ)
    (hslope : d = b ∨ d = -b)
    (hsrc : ∀ᶠ y in 𝓝 x, circularReal.HeadRegular f (a+b*y) ∧ circularReal.HeadRegular g (c+d*y) ∧
      PowerRegular (circularReal.head f (a+b*y)) m ∧ PowerRegular (circularReal.head g (c+d*y)) n) :
    ∃ F : ℝ → ℝ, ∀ᶠ y in 𝓝 x, HasDerivAt F (circularReal.head f (a+b*y)^m * circularReal.head g (c+d*y)^n) y :=
  circularReal_calculus.two_angles f g a b c d x m n hslope hsrc

/-- The same six circular heads over ℂ, without a cut for integer powers. -/
theorem two_angle_circular_complex (f g : AngleHead) (a b c d x : ℂ) (m n : ℤ)
    (hslope : d = b ∨ d = -b)
    (hsrc : ∀ᶠ y in 𝓝 x, circularComplex.HeadRegular f (a+b*y) ∧ circularComplex.HeadRegular g (c+d*y) ∧
      PowerRegular (circularComplex.head f (a+b*y)) m ∧ PowerRegular (circularComplex.head g (c+d*y)) n) :
    ∃ F : ℂ → ℂ, ∀ᶠ y in 𝓝 x,
      HasDerivAt F (circularComplex.head f (a+b*y)^m * circularComplex.head g (c+d*y)^n) y :=
  circularComplex_calculus.two_angles f g a b c d x m n hslope hsrc

/-- Products of powers of real sinh, cosh, tanh, coth, sech and csch, with
integer orders and equal or opposite slopes. -/
theorem two_angle_hyperbolic_real (f g : AngleHead) (a b c d x : ℝ) (m n : ℤ)
    (hslope : d = b ∨ d = -b)
    (hsrc : ∀ᶠ y in 𝓝 x, hyperbolicReal.HeadRegular f (a+b*y) ∧ hyperbolicReal.HeadRegular g (c+d*y) ∧
      PowerRegular (hyperbolicReal.head f (a+b*y)) m ∧ PowerRegular (hyperbolicReal.head g (c+d*y)) n) :
    ∃ F : ℝ → ℝ, ∀ᶠ y in 𝓝 x,
      HasDerivAt F (hyperbolicReal.head f (a+b*y)^m * hyperbolicReal.head g (c+d*y)^n) y :=
  hyperbolicReal_calculus.two_angles f g a b c d x m n hslope hsrc

/-- The same six hyperbolic heads over ℂ, including phases at which cosh vanishes. -/
theorem two_angle_hyperbolic_complex (f g : AngleHead) (a b c d x : ℂ) (m n : ℤ)
    (hslope : d = b ∨ d = -b)
    (hsrc : ∀ᶠ y in 𝓝 x, hyperbolicComplex.HeadRegular f (a+b*y) ∧ hyperbolicComplex.HeadRegular g (c+d*y) ∧
      PowerRegular (hyperbolicComplex.head f (a+b*y)) m ∧ PowerRegular (hyperbolicComplex.head g (c+d*y)) n) :
    ∃ F : ℂ → ℂ, ∀ᶠ y in 𝓝 x,
      HasDerivAt F (hyperbolicComplex.head f (a+b*y)^m * hyperbolicComplex.head g (c+d*y)^n) y :=
  hyperbolicComplex_calculus.two_angles f g a b c d x m n hslope hsrc

end OSR.RubiExtension
