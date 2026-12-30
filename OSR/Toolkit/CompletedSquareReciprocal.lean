module

public import OSR.Toolkit.ExpandedFactors
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # A reciprocal trinomial without square roots of constants

A quadratic in a possibly nonlinear expression `y` satisfies

`4c (a + b y + c y²) = (b + 2c y)² + 4ac − b²`.

The new residual has a square about its center, not two linear factors
with nonreal coefficients. Its denominator is nonzero precisely where the
source denominator is nonzero on the chart `c ≠ 0`. This works for any
discriminant; in particular it closes the real negative-discriminant gap.
The weight outside the reciprocal is untouched.
-/

namespace OSR.Toolkit.CompletedSquareReciprocal

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul

abbrev a := Expr.var "a"
abbrev b := Expr.var "b"
abbrev c := Expr.var "c"
abbrev genuine : Condition := .ne c (.int 0)
abbrev reciprocalTrinomial (y y₂ : Expr) := Expr.pow (a +ₑ b *ₑ y +ₑ c *ₑ y₂) (.int (-1))
abbrev slope (y : Expr) := b +ₑ .int 2 *ₑ c *ₑ y
abbrev completedDenominator (y : Expr) :=
  .pow (slope y) (.int 2) +ₑ (.int 4 *ₑ a *ₑ c +ₑ .int (-1) *ₑ .pow b (.int 2))
abbrev normalizedReciprocal (y : Expr) : Expr := .app2 .div (.int 4 *ₑ c) (completedDenominator y)

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Completing the square gives the same reciprocal without a new pole. -/
theorem read_completed_square {a b c y : 𝕜} (hc : c ≠ 0) (hq : a + b*y + c*y^2 ≠ 0) :
    (b + 2*c*y)^2 + (4*a*c + -(b^2)) ≠ 0 ∧
    (4*c) / ((b + 2*c*y)^2 + (4*a*c + -(b^2))) = (a + b*y + c*y^2)⁻¹ := by
  have h : (b + 2*c*y)^2 + (4*a*c + -(b^2)) = (4*c) * (a + b*y + c*y^2) := by ring
  rw [h]
  have hc₄ : 4*c ≠ 0 := mul_ne_zero (by norm_num) hc
  exact ⟨mul_ne_zero hc₄ hq, by field_simp [hc₄, hq]⟩

/-- Read the replacement at the same assignment. The square identity is
    supplied by the source's written powers, which need not be literal. -/
theorem evaluate_completed_square (L : InterpretationLaws I P) {y y₂ : Expr} {ρ : String → 𝕜}
    (hc : ρ "c" ≠ 0)
    (hs : evalWithPowers I P ρ y₂ = (evalWithPowers I P ρ y)^2)
    (hF : DefinedWithPowers I P ρ (reciprocalTrinomial y y₂)) :
    DefinedWithPowers I P ρ (normalizedReciprocal y) ∧
      evalWithPowers I P ρ (normalizedReciprocal y) = evalWithPowers I P ρ (reciprocalTrinomial y y₂) := by
  let u := evalWithPowers I P ρ y
  have hy : DefinedWithPowers I P ρ y := hF.1.1.2.2
  have hq : ρ "a" + ρ "b"*u + ρ "c"*u^2 ≠ 0 := by
    have hz : evalWithPowers I P ρ (a +ₑ b *ₑ y +ₑ c *ₑ y₂) ≠ 0 := by
      rcases hF.2.2 with ⟨_, k, hk, h⟩ | h
      · have hk' : (-1 : 𝕜) = (k : 𝕜) := by
          simpa [evalWithPowers] using (I.toInt?_eq _ _).mp hk
        have hk₀ : k = -1 := by exact_mod_cast hk'.symm
        rw [hk₀] at h
        exact h (by decide)
      · exact L.pow.ne_zero _ _ h
    simpa only [evalWithPowers, hs, u] using hz
  obtain ⟨hd, hv⟩ := read_completed_square hc hq
  constructor
  · have hS : DefinedWithPowers I P ρ (slope y) := ⟨trivial, ⟨⟨trivial, trivial⟩, hy⟩⟩
    have sq_def {E : Expr} (hE : DefinedWithPowers I P ρ E) :
        DefinedWithPowers I P ρ (.pow E (.int 2)) := by
      refine ⟨hE, trivial, Or.inl ⟨rfl, 2, ?_, by omega⟩⟩
      exact (I.toInt?_eq _ _).2 (by simp [evalWithPowers])
    have hD : DefinedWithPowers I P ρ (completedDenominator y) :=
      ⟨sq_def hS, ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨trivial, sq_def (show DefinedWithPowers I P ρ b from trivial)⟩⟩⟩
    refine ⟨⟨trivial, trivial⟩, hD, ?_⟩
    simpa [completedDenominator, slope, evalWithPowers, L.pow.pow_two, u] using hd
  · simpa [normalizedReciprocal, reciprocalTrinomial, completedDenominator, slope, evalWithPowers,
      L.pow.pow_two, L.pow.pow_neg_one, hs, u] using hv

/-- Replace only the reciprocal factor, for any collection of existing weights.
    The order identity may be discharged from a condition or from literal powers. -/
theorem completed_square_reduction (L : InterpretationLaws I P) {F H y y₂ : Expr} {cs : List Condition}
    (hc : genuine ∈ cs)
    (hFactor : F.factors.Perm (H.cofactors.flatMap Expr.factors ++ (reciprocalTrinomial y y₂).factors))
    (hReplacement : H.expandedFactor = normalizedReciprocal y)
    (hSquare : ∀ env : String → 𝕜, (∀ q ∈ cs, ConditionHoldsWithPowers I P env q) → ∀ t : 𝕜,
      let ρ := Function.update env "x" t
      DefinedWithPowers I P ρ (reciprocalTrinomial y y₂) →
      evalWithPowers I P ρ y₂ = (evalWithPowers I P ρ y)^2) :
    ReductionHoldsForAllExponents I P "x" cs F (.var "I1") [("I1", H)] := by
  refine reductionHoldsForAllExponents_expand_factor (by decide) hFactor fun env hcs t hF => ?_
  rw [hReplacement]
  have hc' : env "c" ≠ 0 := by simpa [genuine, ConditionHoldsWithPowers, evalWithPowers] using (hcs _ hc).2.2
  exact evaluate_completed_square L (by simpa [Function.update_of_ne] using hc') (hSquare env hcs t hF) hF

omit [CharZero 𝕜] in
/-- A repeated written exponent is one square of the same power, not the
    result of changing the base or joining powers of different bases. -/
theorem square_of_written_power (L : InterpretationLaws I P) {u n n₂ : 𝕜}
    (hn : n₂ = 2*n) (hu : P.powDefined u n) : P.pow u n₂ = (P.pow u n)^2 := by
  rw [show n₂ = n + n by linear_combination hn, (L.alg.add u n n hu hu).2, pow_two]

/-! ### The two written degree patterns -/

abbrev quarticY := Expr.pow (.var "x") (.int 2)
abbrev quarticY₂ := Expr.pow (.var "x") (.int 4)
abbrev quarticTests : List Condition := [genuine]

/-- Literal powers include `x = 0`; computing their square does not
    introduce a nonzero-base assumption. -/
theorem quartic_reduction (L : InterpretationLaws I P) (W : Expr) :
    ReductionHoldsForAllExponents I P "x" quarticTests (W *ₑ reciprocalTrinomial quarticY quarticY₂)
      (.var "I1") [("I1", W *ₑ normalizedReciprocal quarticY)] := by
  refine completed_square_reduction L (y₂ := quarticY₂) (by simp [quarticTests]) ?_ rfl ?_
  · simp [Expr.factors, Expr.cofactors]
  · intro env hc u ρ hF
    have h₄ : P.pow u 4 = u ^ 4 := by simpa using L.pow.pow_int u 4
    simpa [quarticY, quarticY₂, evalWithPowers, ρ, L.pow.pow_two, h₄] using
      (pow_mul u 2 2)

abbrev sparseY := Expr.pow (.var "x") (.var "n")
abbrev sparseY₂ := Expr.pow (.var "x") (.var "n2")
abbrev doubleOrder : Condition := .eq (.var "n2") (.int 2 *ₑ .var "n")
abbrev sparseTests : List Condition := [genuine, doubleOrder]

/-- With a variable written exponent, its defined value is already in the
    source. The doubled power is read by the same-base addition law, not by
    taking a principal square root of `x^(2n)`. -/
theorem sparse_reduction (L : InterpretationLaws I P) (W : Expr) :
    ReductionHoldsForAllExponents I P "x" sparseTests (W *ₑ reciprocalTrinomial sparseY sparseY₂)
      (.var "I1") [("I1", W *ₑ normalizedReciprocal sparseY)] := by
  refine completed_square_reduction L (y₂ := sparseY₂) (by simp [sparseTests]) ?_ rfl ?_
  · simp [Expr.factors, Expr.cofactors]
  · intro env hc u ρ hF
    have hn : env "n2" = 2 * env "n" := by
      simpa [doubleOrder, evalWithPowers] using (hc doubleOrder (by simp [sparseTests])).2.2
    have hp : P.powDefined u (env "n") := by
      simpa [sparseY, evalWithPowers, Expr.closed, ρ] using hF.1.1.2.2.2.2
    simpa [sparseY, sparseY₂, evalWithPowers, ρ] using square_of_written_power L hn hp

end OSR.Toolkit.CompletedSquareReciprocal
