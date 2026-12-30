module

public import OSR.RubiExtension.Chapter04.Section04_07.AnglePairs
public import OSR.RubiExtension.Chapter04.Section04_07.TwoDenominatorSplit
import Mathlib.Tactic.Ring

@[expose] public section

/-! # The two denominator charts are complementary

Sine and cosine here denote either the circular or the hyperbolic pair.
The determinant is the sine of the phase difference for like bases, and
its cosine for unlike bases. A zero determinant gives proportional bases.
-/

namespace OSR.RubiExtension

/-- Which member of a circular or hyperbolic pair is used. -/
inductive AngleBase where
  | sine
  | cosine
  deriving DecidableEq

variable {K : Type} [Field K]

/-- The value of a selected member of the pair. -/
def AnglePair.base (P : AnglePair K) (f : AngleBase) : K → K :=
  match f with
  | .sine => P.S
  | .cosine => P.C

/-- The selection determinant for a pair of bases, at phase difference `δ`. -/
def AnglePair.determinant (P : AnglePair K) (f g : AngleBase) (δ : K) : K :=
  if f = g then P.S δ else P.C δ

/-- A zero determinant makes the first base a nonzero constant times the second.
For mixed complex hyperbolic bases this constant need not be a real sign. -/
theorem AnglePair.proportionalBases (P : AnglePair K) (f g : AngleBase) (δ : K)
    (h : P.determinant f g δ = 0) :
    ∃ c : K, c ≠ 0 ∧ ∀ z, P.base f (δ+z) = c * P.base g z := by
  cases f <;> cases g
  · change P.S δ = 0 at h
    refine ⟨P.C δ, P.c_ne_zero_of_s_eq_zero h, fun z => ?_⟩
    simp [AnglePair.base, P.sadd, h]
  · change P.C δ = 0 at h
    have ht : P.k * P.S δ ^ 2 = 1 := by simpa [h] using P.unit δ
    refine ⟨P.S δ, fun hz => by simp [hz] at ht, fun z => ?_⟩
    simp [AnglePair.base, P.sadd, h]
  · change P.C δ = 0 at h
    have ht : P.k * P.S δ ^ 2 = 1 := by simpa [h] using P.unit δ
    have hk : P.k ≠ 0 := fun hz => by simp [hz] at ht
    have hS : P.S δ ≠ 0 := fun hz => by simp [hz] at ht
    refine ⟨-P.k * P.S δ, mul_ne_zero (neg_ne_zero.mpr hk) hS, fun z => ?_⟩
    simp only [AnglePair.base, P.cadd, h, zero_mul]
    ring
  · change P.S δ = 0 at h
    refine ⟨P.C δ, P.c_ne_zero_of_s_eq_zero h, fun z => ?_⟩
    simp [AnglePair.base, P.cadd, h]

/-- The two coefficients in the determinant identity. These are polynomial
in the angular bases and introduce no poles. -/
def AnglePair.bezoutCoefficients (P : AnglePair K) (f g : AngleBase) (u v : K) : K × K :=
  match f, g with
  | .sine, .sine => (P.C v, -P.C u)
  | .cosine, .cosine => (-P.S v, P.S u)
  | .sine, .cosine => (P.k * P.S v, P.C u)
  | .cosine, .sine => (P.C v, P.k * P.S u)

/-- The determinant of the pair is in the ideal of the two bases. -/
theorem AnglePair.bezout (P : AnglePair K) (f g : AngleBase) (u v : K) :
    P.base f u * (P.bezoutCoefficients f g u v).1 + P.base g v * (P.bezoutCoefficients f g u v).2 =
      P.determinant f g (u-v) := by
  cases f <;> cases g <;> simp [AnglePair.base, AnglePair.bezoutCoefficients, AnglePair.determinant,
    P.ssub, P.csub] <;> ring

/-- With a nonzero determinant, the `r+s`-term split removes one denominator
in every term, for all three pairings and in either ordering. -/
theorem AnglePair.splitDenominators (P : AnglePair K) (f g : AngleBase) (u v : K) (r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) (hf : P.base f u ≠ 0) (hg : P.base g v ≠ 0)
    (hD : P.determinant f g (u-v) ≠ 0) :
    let D := P.determinant f g (u-v)
    let (L, M) := P.bezoutCoefficients f g u v
    let n := r+s-1
    P.base f u ^ (-(r : ℤ)) * P.base g v ^ (-(s : ℤ)) =
      ∑ i ∈ Finset.range (n+1), (n.choose i : K) * (L/D) ^ (i : ℤ) * (M/D) ^ ((n : ℤ)-i) *
        P.base f u ^ ((i : ℤ)-r) * P.base g v ^ ((n : ℤ)-i-s) :=
  splitTwoDenominators_sum _ _ _ _ _ r s hr hs hf hg hD (P.bezout f g u v)

end OSR.RubiExtension
