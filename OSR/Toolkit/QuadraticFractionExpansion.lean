module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.QuadraticPartialFractions

@[expose] public section

/-! # Explicit partial fractions of a weighted linear numerator over a quadratic -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local postfix:max " ⁻¹ₑ" => fun e => Expr.pow e (Expr.int (-1))

/-- The discriminant of `a + b y + c y²`. -/
def quadraticFractionDiscriminant (a b c : Expr) : Expr :=
  .pow b (.int 2) +ₑ .int (-4) *ₑ a *ₑ c

/-- A square root of a nonzero constant, including on the complex negative real axis.
The logarithm is used only for its value, not its derivative. -/
def quadraticFractionCoefficientRoot (δ : Expr) : Expr :=
  .app1 .exp (.app2 .div (.app1 .ln δ) (.int 2))

structure QuadraticFractionRootLaw {𝕜 : Type} [Field 𝕜] (I : FieldInterpretation 𝕜) : Prop where
  sq : ∀ z, I.lnDefined z → I.exp (I.ln z / 2) ^ 2 = z

theorem QuadraticFractionRootLaw.real : QuadraticFractionRootLaw FieldInterpretation.real := by
  constructor
  intro z hz
  change 0 < z at hz
  change Real.exp (Real.log z / 2) ^ 2 = z
  rw [pow_two, ← Real.exp_add, show Real.log z / 2 + Real.log z / 2 = Real.log z by ring, Real.exp_log hz]

theorem QuadraticFractionRootLaw.complex : QuadraticFractionRootLaw FieldInterpretation.complex := by
  constructor
  intro z hz
  change z ≠ 0 at hz
  change Complex.exp (Complex.log z / 2) ^ 2 = z
  rw [pow_two, ← Complex.exp_add, show Complex.log z / 2 + Complex.log z / 2 = Complex.log z by ring,
    Complex.exp_log hz]

/-- The two simple fractions for `W · (f + g y)/(a + b y + c y²)`, where `r² = b² − 4ac`.
The independent weight `W` may use any defined powers or functions. -/
def quadraticFractionExpansion (W y b c f g r : Expr) : Expr :=
  let s := (b *ₑ g +ₑ .int (-2) *ₑ f *ₑ c) *ₑ r⁻¹ₑ
  W *ₑ ((g +ₑ s) *ₑ (b +ₑ r +ₑ .int 2 *ₑ c *ₑ y)⁻¹ₑ +ₑ
    (g +ₑ .int (-1) *ₑ s) *ₑ (b +ₑ .int (-1) *ₑ r +ₑ .int 2 *ₑ c *ₑ y)⁻¹ₑ)

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I} {ρ : String → 𝕜}

/-- At a repeated root the two terms have first and second powers of the same linear divisor. -/
def repeatedQuadraticFractionExpansion (W y b c f g : Expr) : Expr :=
  let d := b +ₑ .int 2 *ₑ c *ₑ y
  W *ₑ (.int 2 *ₑ g *ₑ d⁻¹ₑ +ₑ (.int 4 *ₑ c *ₑ f +ₑ .int (-2) *ₑ b *ₑ g) *ₑ .pow d (.int (-2)))

local notation "D" => DefinedWithPowers I P ρ
local notation "V" => evalWithPowers I P ρ

omit [CharZero 𝕜] in
theorem quadratic_fraction_discriminant_read (L : InterpretationLaws I P) {a b c : Expr} :
    V (quadraticFractionDiscriminant a b c) = V b ^ 2 + -1 * 4 * V a * V c := by
  simp [quadraticFractionDiscriminant, evalWithPowers, L.pow.pow_two]

theorem quadratic_fraction_expansion_read (L : InterpretationLaws I P) {W y a b c f g r : Expr}
    (hd : D W ∧ D y ∧ D b ∧ D c ∧ D f ∧ D g ∧ D r)
    (hr : V r ^ 2 = V b ^ 2 + -1 * 4 * V a * V c) (hr0 : V r ≠ 0) (hc : V c ≠ 0)
    (hq : V a + V b * V y + V c * V y ^ 2 ≠ 0) :
    D (quadraticFractionExpansion W y b c f g r) ∧
      V (quadraticFractionExpansion W y b c f g r) =
        V W * ((V f + V g * V y) * (V a + V b * V y + V c * V y ^ 2)⁻¹) := by
  obtain ⟨h₁, h₂, he⟩ := quadratic_partial_fractions_linear (V f) (V g) hr hr0 hc hq
  obtain ⟨hw, hy, hb, hc', hf, hg, hrd⟩ := hd
  simp only [quadraticFractionExpansion, DefinedWithPowers, evalWithPowers, Int.cast_neg, Int.cast_ofNat,
    Int.cast_one, L.pow.pow_neg_one]
  have he' := congrArg (V W * ·) he
  have hn (z : 𝕜) (hz : z ≠ 0) : P.powDefined z (-1) := by
    simpa using L.pow.int_defined z (-1) hz
  simp only [hw, hy, hb, hc', hf, hg, hrd, hr0, h₁, h₂, hn _ hr0, hn _ h₁, hn _ h₂, true_and, and_true, true_or, or_true]
  convert he' using 1; ring

/-- The square of the repeated linear factor is `4c` times the original denominator. -/
theorem repeated_quadratic_fraction_expansion_read (L : InterpretationLaws I P) {W y a b c f g : Expr}
    (hd : D W ∧ D y ∧ D b ∧ D c ∧ D f ∧ D g)
    (hr : V b ^ 2 + -1 * 4 * V a * V c = 0) (hc : V c ≠ 0)
    (hq : V a + V b * V y + V c * V y ^ 2 ≠ 0) :
    D (repeatedQuadraticFractionExpansion W y b c f g) ∧
      V (repeatedQuadraticFractionExpansion W y b c f g) =
        V W * ((V f + V g * V y) * (V a + V b * V y + V c * V y ^ 2)⁻¹) := by
  obtain ⟨hw, hy, hb, hc', hf, hg⟩ := hd
  let q := V a + V b * V y + V c * V y ^ 2
  let d := V b + 2 * V c * V y
  have hdq : d ^ 2 = 4 * V c * q := by dsimp [d,q]; linear_combination hr
  have hd0 : d ≠ 0 := by
    intro hz
    have he : (4 : 𝕜) * V c * q = 0 := by rw [← hdq, hz]; simp
    exact (mul_ne_zero (mul_ne_zero (by norm_num) hc) hq) he
  have h1 : P.powDefined d (-1) := by simpa using L.pow.int_defined d (-1) hd0
  have h2 : P.powDefined d (-2) := by simpa using L.pow.int_defined d (-2) hd0
  have h2v : P.pow d (-2) = (d ^ 2)⁻¹ := by simpa using L.pow.pow_int d (-2)
  dsimp only [d] at h1 h2 h2v
  simp only [repeatedQuadraticFractionExpansion, DefinedWithPowers, evalWithPowers, Int.cast_neg, Int.cast_ofNat,
    Int.cast_one, L.pow.pow_neg_one, hw, hy, hb, hc', hf, hg, h1, h2, h2v, true_and, and_true, or_true]
  change V W * (2 * V g * d⁻¹ + (4 * V c * V f + -2 * V b * V g) * (d ^ 2)⁻¹) =
    V W * ((V f + V g * V y) * q⁻¹)
  congr 1
  rw [hdq]
  have hq' : q ≠ 0 := hq
  field_simp [hc, hq', hd0]
  dsimp [d, q]
  linear_combination -2 * V g * hr

theorem quadratic_coordinate_pow_four {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (v : 𝕜) :
    P.pow v 4 = v ^ 4 := by
  simpa using L.pow.pow_int v 4

end OSR.Toolkit
