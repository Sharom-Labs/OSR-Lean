module

public import Mathlib.Analysis.Complex.Basic
public import OSR.RubiExtension.Chapter04.Section04_07.TwoAngleNormalization
import Mathlib.Analysis.Calculus.Deriv.Mul -- shake: keep (derivative method notation)

@[expose] public section

/-! # Derivative statements for the finite-head Rubi normalization rules

The guard on the head symbols is the six-element `AngleHead` type. The
`Switch` expressions compute `AngleHead.orders`. `u` is independent of `x`.
The residual primitive is arbitrary; the domain used is the source domain,
not a claim that normalization fills any canceled pole.
-/

namespace OSR.RubiExtension

variable {K : Type} [NontriviallyNormedField K]

/-- A reciprocal or quotient head, as distinct from either basic head. -/
def AngleHead.IsQuotient : AngleHead → Prop
  | .sin | .cos => False
  | .tan | .cot | .sec | .csc => True

/-- Statement of the equal-slope Rubi normalization rule. -/
def EqualSlopeNormalization (P : AnglePair K) : Prop :=
  ∀ (f g : AngleHead) (u a b c d x : K) (m n : ℤ) (I : K → K),
    b ≠ 0 → d = b → a ≠ c → (f.IsQuotient ∨ g.IsQuotient) →
    P.HeadRegular f (a+b*x) → PowerRegular (P.head f (a+b*x)) m →
    P.HeadRegular g (c+d*x) → PowerRegular (P.head g (c+d*x)) n →
    HasDerivAt I
      (u * P.S (a+b*x) ^ (f.orders m).1 * P.C (a+b*x) ^ (f.orders m).2 *
        P.S (c+b*x) ^ (g.orders n).1 * P.C (c+b*x) ^ (g.orders n).2) x →
    HasDerivAt I (u * P.head f (a+b*x) ^ m * P.head g (c+d*x) ^ n) x

/-- Statement of the opposite-slope Rubi normalization rule. -/
def OppositeSlopeNormalization (P : AnglePair K) : Prop :=
  ∀ (f g : AngleHead) (u a b c d x : K) (m n : ℤ) (I : K → K),
    b ≠ 0 → d = -b →
    P.HeadRegular f (a+b*x) → PowerRegular (P.head f (a+b*x)) m →
    P.HeadRegular g (c+d*x) → PowerRegular (P.head g (c+d*x)) n →
    HasDerivAt I
      (u * P.S (a+b*x) ^ (f.orders m).1 * P.C (a+b*x) ^ (f.orders m).2 *
        P.S (-c+b*x) ^ (g.orders n).1 * P.C (-c+b*x) ^ (g.orders n).2) x →
    HasDerivAt (fun t => (-1 : K) ^ (g.orders n).1 * I t)
      (u * P.head f (a+b*x) ^ m * P.head g (c+d*x) ^ n) x

theorem AnglePair.equal_slope_normalization (P : AnglePair K) : EqualSlopeNormalization P := by
  intro f g u a b c d x m n I _ hd _ _ hf hm hg hn hI
  subst d
  have h₁ := (P.head_normal_form f (a+b*x) m hf hm).2.2
  have h₂ := (P.head_normal_form g (c+b*x) n hg hn).2.2
  rw [h₁, h₂, AnglePair.pairedPower, AnglePair.pairedPower]
  convert hI using 1 <;> ac_rfl

theorem AnglePair.opposite_slope_normalization (P : AnglePair K) : OppositeSlopeNormalization P := by
  intro f g u a b c d x m n I _ hd hf hm hg hn hI
  have h₁ := (P.head_normal_form f (a+b*x) m hf hm).2.2
  have h₂ := (P.head_normal_form g (c+d*x) n hg hn).2.2
  have he : c+d*x = -(-c+b*x) := by rw [hd]; ring
  rw [h₁, h₂, he, P.reflect, AnglePair.pairedPower, AnglePair.pairedPower]
  convert hI.const_mul ((-1 : K) ^ (g.orders n).1) using 1 <;> ac_rfl

theorem normalize_circular_heads_holds_real : EqualSlopeNormalization circularReal :=
  circularReal.equal_slope_normalization

theorem normalize_circular_heads_holds_complex : EqualSlopeNormalization circularComplex :=
  circularComplex.equal_slope_normalization

theorem reflect_and_normalize_circular_holds_real : OppositeSlopeNormalization circularReal :=
  circularReal.opposite_slope_normalization

theorem reflect_and_normalize_circular_holds_complex : OppositeSlopeNormalization circularComplex :=
  circularComplex.opposite_slope_normalization

theorem normalize_hyperbolic_heads_holds_real : EqualSlopeNormalization hyperbolicReal :=
  hyperbolicReal.equal_slope_normalization

theorem normalize_hyperbolic_heads_holds_complex : EqualSlopeNormalization hyperbolicComplex :=
  hyperbolicComplex.equal_slope_normalization

theorem reflect_and_normalize_hyperbolic_holds_real : OppositeSlopeNormalization hyperbolicReal :=
  hyperbolicReal.opposite_slope_normalization

theorem reflect_and_normalize_hyperbolic_holds_complex : OppositeSlopeNormalization hyperbolicComplex :=
  hyperbolicComplex.opposite_slope_normalization

end OSR.RubiExtension
