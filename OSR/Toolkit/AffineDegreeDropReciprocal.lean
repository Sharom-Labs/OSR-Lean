module

public import OSR.Toolkit.CompletedSquareReciprocal
public import OSR.Toolkit.VariantCoverage

@[expose] public section

/-! # Normalize a reciprocal when the quadratic coefficient vanishes

For `a + b*y + c*y₂`, the condition `c=0` drops the source to the
coordinate `y`. If `b≠0`, the reciprocal is `b⁻¹/(a/b+y)`. The source
AST and its domain are unchanged: in particular this does not excuse an
undefined occurrence of `y₂` in the source. The new residual no longer
needs `y₂`, nor the square root of the quadratic discriminant.
-/

namespace OSR.Toolkit.AffineDegreeDropReciprocal

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.CompletedSquareReciprocal (a b c genuine reciprocalTrinomial)

local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local infixl:70 " /ₑ " => Expr.app2 BinaryOperation.div

abbrev zeroLeading : Condition := .eq c (.int 0)
abbrev nonzeroLinear : Condition := .ne b (.int 0)
abbrev tests := [zeroLeading, nonzeroLinear]
abbrev normalized (Y : Expr) := Expr.pow b (.int (-1)) /ₑ (a /ₑ b +ₑ Y)

/-- The affine reciprocal requires no test on the constant term. -/
theorem affine_normalization {K : Type} [Field K] {a b y : K}
    (hb : b ≠ 0) (hQ : a + b*y ≠ 0) :
    a/b + y ≠ 0 ∧ b⁻¹ / (a/b + y) = (a + b*y)⁻¹ := by
  have he : b*(a/b+y) = a+b*y := by field_simp
  have hd : a/b+y ≠ 0 := by
    intro h
    exact hQ (by rw [← he, h, mul_zero])
  refine ⟨hd, ?_⟩
  rw [← he, mul_inv_rev, div_eq_mul_inv, mul_comm]

/-- Same evaluation as the written reciprocal at any source assignment. -/
theorem evaluated {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    {Y Y₂ : Expr} {ρ : String → K} (hc : ρ "c" = 0) (hb : ρ "b" ≠ 0)
    (hF : DefinedWithPowers I P ρ (reciprocalTrinomial Y Y₂)) :
    DefinedWithPowers I P ρ (normalized Y) ∧
      evalWithPowers I P ρ (normalized Y) = evalWithPowers I P ρ (reciprocalTrinomial Y Y₂) := by
  let y := evalWithPowers I P ρ Y
  have hY : DefinedWithPowers I P ρ Y := hF.1.1.2.2
  have hQ : ρ "a" + ρ "b" * y ≠ 0 := by
    have hn : evalWithPowers I P ρ (a +ₑ b *ₑ Y +ₑ c *ₑ Y₂) ≠ 0 := by
      rcases hF.2.2 with ⟨_, k, hk, h⟩ | h
      · have hk' : (-1 : K) = (k : K) := by
          simpa [evalWithPowers] using (I.toInt?_eq _ _).mp hk
        have hk₀ : k = -1 := by exact_mod_cast hk'.symm
        subst k
        exact h (by decide)
      · exact L.pow.ne_zero _ _ h
    simpa [evalWithPowers, reciprocalTrinomial, hc, y] using hn
  obtain ⟨hd, he⟩ := affine_normalization hb hQ
  refine ⟨?_, ?_⟩
  · have hbn : DefinedWithPowers I P ρ (.pow b (.int (-1))) :=
      ⟨trivial, trivial, .inl ⟨rfl, -1, (I.toInt?_eq _ _).2 (by simp [evalWithPowers]), fun _ => hb⟩⟩
    exact ⟨hbn, ⟨⟨trivial, trivial, hb⟩, hY⟩, hd⟩
  · simpa [normalized, reciprocalTrinomial, evalWithPowers, L.pow.pow_neg_one, hc, y] using he

/-- A single reduction lemma handles literal quartics and doubled symbolic
orders: no relation on the orders is needed on the degree-drop chart. -/
theorem lower {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (W Y Y₂ : Expr) :
    ReductionHoldsForAllExponents I P "x" tests (W *ₑ reciprocalTrinomial Y Y₂) (.var "I1")
      [("I1", W *ₑ normalized Y)] := by
  refine reductionHoldsForAllExponents_expand_factor (e := reciprocalTrinomial Y Y₂) (by decide) ?_ fun env hc t hF => ?_
  · simp [Expr.factors, Expr.cofactors]
  · have hz : env "c" = 0 := by
      simpa [zeroLeading, evalWithPowers] using (hc zeroLeading List.mem_cons_self).2.2
    have hb : env "b" ≠ 0 := by
      simpa [nonzeroLinear, evalWithPowers] using (hc nonzeroLinear (List.mem_cons_of_mem _ List.mem_cons_self)).2.2
    exact evaluated L (by simpa [Function.update_of_ne] using hz) (by simpa [Function.update_of_ne] using hb) hF

abbrev discriminant : Expr :=
  Expr.pow b (.int 2) +ₑ .int (-1) *ₑ .int 4 *ₑ a *ₑ c
abbrev hasDiscriminant : Condition := .ne discriminant (.int 0)

/-- A nonzero discriminant forces a nonzero affine slope after the degree
loss, with no positivity premise on a root or on any source parameter. -/
theorem covers_real {r quadratic affine : CalculusRule}
    (hdisc : hasDiscriminant ∈ r.conditions)
    (hquad : ∀ q ∈ quadratic.conditions, q = genuine ∨ q ∈ r.conditions)
    (haff : affine.conditions = tests)
    (hmatchQ : quadratic.x = r.x ∧ quadratic.body = r.body ∧ quadratic.independent = r.independent)
    (hmatchA : affine.x = r.x ∧ affine.body = r.body ∧ affine.independent = r.independent)
    (hcutQ : quadratic.offCutReal = [] ∧ quadratic.excluded = [])
    (hcutA : affine.offCutReal = [] ∧ affine.excluded = [])
    (sample : ∃ (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ),
      E.Admits HeadSemantics.real [] ∧ (CoverageReading.real E).SourceAt r env t) :
    r.CoveredByVariants [] [quadratic, affine] .real := by
  refine ⟨by simp, ?_, sample, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro _ (rfl | rfl)
    · exact hmatchQ
    · exact hmatchA
  · intro E _ env t ht
    have hD := (ht.1 _ hdisc).2.2
    by_cases hz : env "c" = 0
    · have hb : env "b" ≠ 0 := by
        intro h0
        exact hD (by simp [discriminant, evalWithPowers, hz, h0,
          (InterpretationLaws.realWithHeads E).pow.pow_two])
      refine ⟨affine, by simp, ?_, ?_⟩
      · intro q hq
        rw [haff] at hq
        simp only [tests, List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · simpa [CoverageReading.real, zeroLeading, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hz
        · simpa [CoverageReading.real, nonzeroLinear, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hb
      · simpa only [CoverageReading.real, hmatchA.1, hmatchA.2.1, hcutA.1, hcutA.2,
          undefinedOnBranchCutsOf, undefinedAtZerosOf] using ht.2
    · refine ⟨quadratic, by simp, ?_, ?_⟩
      · intro q hq
        rcases hquad q hq with rfl | h
        · simpa [CoverageReading.real, genuine, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hz
        · exact ht.1 q h
      · simpa only [CoverageReading.real, hmatchQ.1, hmatchQ.2.1, hcutQ.1, hcutQ.2,
          undefinedOnBranchCutsOf, undefinedAtZerosOf] using ht.2

end OSR.Toolkit.AffineDegreeDropReciprocal
