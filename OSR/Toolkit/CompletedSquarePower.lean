module

public import OSR.Toolkit.CompletedSquareReciprocal
import OSR.Toolkit.MathlibImports

@[expose] public section

/-! # Quadratic-power rewrites without a constant radical

Complete the square *inside* the unchanged exponent. No power product
or branch change is involved. This preserves both the value and the domain
of the source power, including a zero of the quadratic when that power is
itself defined there.
-/

namespace OSR.Toolkit.CompletedSquarePower

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul

abbrev a := Expr.var "a"
abbrev b := Expr.var "b"
abbrev c := Expr.var "c"
abbrev x := Expr.var "x"
abbrev x₂ := Expr.pow x (.int 2)
abbrev quadratic : Expr := a +ₑ b *ₑ x +ₑ c *ₑ x₂
abbrev binomial : Expr := a +ₑ c *ₑ x₂
abbrev center (B : Expr) := B +ₑ .int 2 *ₑ c *ₑ x
abbrev squareNumerator (B : Expr) : Expr :=
  .pow (center B) (.int 2) +ₑ (.int 4 *ₑ a *ₑ c +ₑ .int (-1) *ₑ .pow B (.int 2))
abbrev squareBase (B : Expr) : Expr := .app2 .div (squareNumerator B) (.int 4 *ₑ c)
abbrev tests : List Condition := [CompletedSquareReciprocal.genuine]

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem read_square (L : InterpretationLaws I P) {ρ : String → 𝕜} {B : Expr}
    (hc : ρ "c" ≠ 0) (hB : DefinedWithPowers I P ρ B) :
    DefinedWithPowers I P ρ (squareBase B) ∧
      evalWithPowers I P ρ (squareBase B) =
        ρ "a" + evalWithPowers I P ρ B * ρ "x" + ρ "c" * (ρ "x") ^ 2 := by
  have sq_def {F : Expr} (hF : DefinedWithPowers I P ρ F) :
      DefinedWithPowers I P ρ (.pow F (.int 2)) := by
    refine ⟨hF, trivial, Or.inl ⟨rfl, 2, ?_, by omega⟩⟩
    exact (I.toInt?_eq _ _).2 (by simp [evalWithPowers])
  have h₄ : (4 : 𝕜) * ρ "c" ≠ 0 := mul_ne_zero (by norm_num) hc
  constructor
  · have hz : DefinedWithPowers I P ρ (center B) := ⟨hB, ⟨⟨trivial, trivial⟩, trivial⟩⟩
    exact ⟨⟨sq_def hz, ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨trivial, sq_def hB⟩⟩⟩,
      ⟨trivial, trivial⟩, by simpa only [evalWithPowers, Int.cast_ofNat] using h₄⟩
  · simp only [squareBase, squareNumerator, center, evalWithPowers, L.pow.pow_two, Int.cast_ofNat,
      Int.cast_neg, Int.cast_one]
    field_simp [h₄]
    ring

private theorem read_power (L : InterpretationLaws I P) {ρ : String → 𝕜} {B Q p : Expr}
    (hc : ρ "c" ≠ 0) (hB : DefinedWithPowers I P ρ B)
    (hQ : evalWithPowers I P ρ Q =
      ρ "a" + evalWithPowers I P ρ B * ρ "x" + ρ "c" * (ρ "x") ^ 2)
    (h : DefinedWithPowers I P ρ (.pow Q p)) :
    DefinedWithPowers I P ρ (.pow (squareBase B) p) ∧
      evalWithPowers I P ρ (.pow (squareBase B) p) = evalWithPowers I P ρ (.pow Q p) := by
  obtain ⟨hd, he⟩ := read_square L hc hB
  rw [← hQ] at he
  refine ⟨⟨hd, h.2.1, ?_⟩, ?_⟩
  · rw [he]
    exact h.2.2
  · change P.pow (evalWithPowers I P ρ (squareBase B)) _ = P.pow (evalWithPowers I P ρ Q) _
    rw [he]

/-- Replace a single power inside a weighted integrand. `hasBase` reads the
written quadratic or the written binomial, without changing the source AST. -/
private theorem reduction (L : InterpretationLaws I P) {F H B Q p : Expr}
    (hasBase : ∀ ρ : String → 𝕜, DefinedWithPowers I P ρ B ∧
      evalWithPowers I P ρ Q = ρ "a" + evalWithPowers I P ρ B * ρ "x" + ρ "c" * (ρ "x") ^ 2)
    (hFactor : F.factors.Perm (H.cofactors.flatMap Expr.factors ++ (Expr.pow Q p).factors))
    (hReplacement : H.expandedFactor = .pow (squareBase B) p) :
    ReductionHoldsForAllExponents I P "x" tests F (.var "I1") [("I1", H)] := by
  refine reductionHoldsForAllExponents_expand_factor (by decide) hFactor fun env hcs t hF => ?_
  rw [hReplacement]
  have hc : env "c" ≠ 0 := by
    simpa [CompletedSquareReciprocal.genuine, ConditionHoldsWithPowers, evalWithPowers] using
      (hcs _ List.mem_cons_self).2.2
  have hc' : Function.update env "x" t "c" ≠ 0 := by simpa [Function.update_of_ne] using hc
  obtain ⟨hB, hQ⟩ := hasBase (Function.update env "x" t)
  exact read_power L hc' hB hQ hF

/-- Complete the square of a trinomial without changing its outer power. -/
theorem quadratic_reduction (L : InterpretationLaws I P) {F H p : Expr}
    (hFactor : F.factors.Perm (H.cofactors.flatMap Expr.factors ++ (Expr.pow quadratic p).factors))
    (hReplacement : H.expandedFactor = .pow (squareBase b) p) :
    ReductionHoldsForAllExponents I P "x" tests F (.var "I1") [("I1", H)] :=
  reduction L (B := b) (fun _ => ⟨trivial, by simp only [evalWithPowers, L.pow.pow_two, Int.cast_ofNat]⟩)
    hFactor hReplacement

/-- The no-linear-term chart does not introduce an otherwise unused coefficient. -/
theorem binomial_reduction (L : InterpretationLaws I P) {F H p : Expr}
    (hFactor : F.factors.Perm (H.cofactors.flatMap Expr.factors ++ (Expr.pow binomial p).factors))
    (hReplacement : H.expandedFactor = .pow (squareBase (.int 0)) p) :
    ReductionHoldsForAllExponents I P "x" tests F (.var "I1") [("I1", H)] :=
  reduction L (B := .int 0) (fun _ => ⟨trivial, by simp only [evalWithPowers, L.pow.pow_two, Int.cast_ofNat,
    Int.cast_zero, zero_mul, add_zero]⟩) hFactor hReplacement

end OSR.Toolkit.CompletedSquarePower
