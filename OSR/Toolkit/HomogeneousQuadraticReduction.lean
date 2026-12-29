module

public import OSR.FractionalPower.Toolkit

@[expose] public section

/-!
# Reduction at a zero quadratic intercept

The primitive of `(c x²)^p` is `x (c x²)^p / (1 + 2p)` off the same
cuts as the original power. Use it by parts against the second quadratic
power without changing the branches of either factor.

For `A = c x²`, `B = d + e x + f x²`, and `D = 1 + 2p`, the returned
expression is `(x A^p B^q - q I₁) / D`, where `I₁` has derivative
`x A^p B^(q-1) (e + 2 f x)`. Only the constant `D` is inverted.
In particular, the second quadratic's discriminant and the resultant of
`A` and `B` do not constrain this zero-intercept chart. The source already
supplies the local nonzero and branch conditions needed by the two powers.

This is a reduction, not a standalone closed form: the residual primitive
may be chosen with any integration constant.
-/

namespace OSR.Toolkit.HomogeneousQuadraticReduction

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

def x : Expr := .var "x"
def a : Expr := .var "a"
def c : Expr := .var "c"
def d : Expr := .var "d"
def e : Expr := .var "e"
def f : Expr := .var "f"
def p : Expr := .var "p"
def q : Expr := .var "q"

def firstBase : Expr := .app2 .add a (.app2 .mul c (.pow x (.int 2)))
def secondBase : Expr := .app2 .add (.app2 .add d (.app2 .mul e x)) (.app2 .mul f (.pow x (.int 2)))
def denominator : Expr := .app2 .add (.int 1) (.app2 .mul (.int 2) p)

/-- The first quadratic has zero intercept, and its power is not resonant. -/
def conditions : List Condition := [.eq a (.int 0), .ne denominator (.int 0)]

/-- Leave the two powers on their original bases. -/
def body : Expr := .app2 .mul (.pow firstBase p) (.pow secondBase q)

/-- The boundary term from integrating the first power against the second. -/
def result : Expr :=
  .app2 .mul (.pow denominator (.int (-1)))
    (.app2 .add (.app2 .mul x body) (.app2 .mul (.app2 .mul (.int (-1)) q) (.var "I1")))

/-- The residual lowers the second order and absorbs its derivative as a weight. -/
def integrals : List (String × Expr) :=
  [("I1", .app2 .mul
    (.app2 .mul (.app2 .mul x (.pow firstBase p)) (.pow secondBase (.app2 .add q (.int (-1)))))
    (.app2 .add e (.app2 .mul (.app2 .mul (.int 2) f) x)))]

private theorem hasDerivAt_homogeneous_weight {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {b t u : 𝕜} (h : P.powDefined (b * t ^ 2) u) :
    HasDerivAt (fun v => v * P.pow (b * v ^ 2) u)
      ((1 + 2 * u) * P.pow (b * t ^ 2) u) t := by
  have hb := K.ne_zero _ _ h
  have ht : t ≠ 0 := fun hz => hb (by simp [hz])
  have hQ : HasDerivAt (fun v : 𝕜 => b * v ^ 2) (2 * b * t) t := by
    convert ((hasDerivAt_id t).pow 2).const_mul b using 1 <;> simp only [id_eq, Pi.pow_apply]; ring
  refine ((hasDerivAt_id t).mul (K.hasDerivAt_comp_div h hQ)).congr_deriv ?_
  simp only [id_eq]
  field_simp [left_ne_zero_of_mul hb, ht, hb]

/-- The reduction holds wherever both source powers are defined. The proof
shifts the second exponent by an integer and never splits a powered product. -/
theorem holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" conditions body result integrals := by
  intro env hcs t hF
  simp [conditions, body, result, integrals, firstBase, secondBase, x, a, c, d, e, f, p, q, denominator,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  obtain ⟨ha, hn⟩ := hcs
  simp only [ha, zero_add] at hF ⊢
  obtain ⟨hA, hB⟩ := hF
  have hshift := hB.mono fun _ h => K.defined_add_neg_one h
  generalize env "c" = c', env "d" = d', env "e" = e', env "f" = f',
    env "p" = p', env "q" = q' at *
  have hD : HasDerivAt (fun v : 𝕜 => d' + e' * v + f' * v ^ 2) (e' + 2 * f' * t) t := by
    convert ((((hasDerivAt_id t).const_mul e').const_add d').add
      (((hasDerivAt_id t).pow 2).const_mul f')) using 1
    · funext v; rfl
    · simp only [id_eq]; ring
  have hPower := K.hasDerivAt_comp (f := fun v => d' + e' * v + f' * v ^ 2) hB.self_of_nhds hD
  rw [sub_eq_add_neg] at hPower
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hh := (hasDerivAt_homogeneous_weight K hA.self_of_nhds).mul hPower
  convert (((hh.sub (hΦ.const_mul q')).const_mul (1 + 2 * p')⁻¹).congr_deriv ?_) using 1
  · funext v; simp only [Pi.sub_apply, Pi.mul_apply, sub_eq_add_neg]; ring
  · field_simp [hn]
    ring

end OSR.Toolkit.HomogeneousQuadraticReduction
