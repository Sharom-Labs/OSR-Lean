module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-!
# Linear combinations of integrals, with conditions that a value exists

`InterpretationLaws.reductionHolds_of_linear_combination` reads the conditions of a rule with `val` and `Dom`. `InterpretationLaws.linear_combination_holds_of_defined_condition` does the
same and also gives the content of the conditions `Cond.defined e`, read with `Dom`.

`InterpretationLaws.pow_neg_eq_inv_pow` and `InterpretationLaws.pow_add_half_eq_mul_sqrt` are the two steps with exponents that the rules for
`(a + b x ^ 2 + c x ^ 4) ^ p / (d + e x ^ 2)` need.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The expressions that the conditions `Condition.defined e` name have a value. -/
def DefinednessConditionsHold (I : FieldInterpretation 𝕜) (P : PowerExtension I) (ρ : String → 𝕜) : List Condition → Prop
  | [] => True
  | .defined e :: cs => TermIsDefined I P ρ e ∧ DefinednessConditionsHold I P ρ cs
  | _ :: cs => DefinednessConditionsHold I P ρ cs

theorem InterpretationLaws.definednessConditionsHold_of_allConditionsHold (L : InterpretationLaws I P) (ρ : String → 𝕜) :
    ∀ cs : List Condition, AllConditionsHold I P ρ cs → DefinednessConditionsHold I P ρ cs
  | [], _ => trivial
  | c :: cs, h => by
    have ih := L.definednessConditionsHold_of_allConditionsHold ρ cs h.2
    cases c with
    | defined e => exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff ρ e).2.1 ((L.conditionHoldsWithPowers_iff_conditionHolds ρ (.defined e)).2 h.1), ih⟩
    | _ => exact ih

/-- **Linear combinations of integrals**, with conditions that a value exists. -/
theorem InterpretationLaws.linear_combination_holds_of_defined_condition (L : InterpretationLaws I P) {cs : List Condition} {F G : Expr}
    {ints : List (String × Expr)} (hG : isLinearInIntegrals "x" (ints.map (·.1)) G = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → DefinednessConditionsHold I P env cs → ∀ x : 𝕜,
      TermIsDefined I P (Function.update env "x" x) F →
        AllIntegrandsDefined I P (Function.update env "x" x) ints ∧
          TermIsDefined I P (assignmentWithIntegrals I P (Function.update env "x" x) env ints) G ∧
            exprValue I P (assignmentWithIntegrals I P (Function.update env "x" x) env ints) G =
              exprValue I P (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents I P "x" cs F G ints :=
  L.reductionHolds_of_linear_combination hG fun env hc => h env hc (L.definednessConditionsHold_of_allConditionsHold env cs hc)

/-- The power with the opposite exponent. -/
theorem InterpretationLaws.pow_neg_eq_inv_pow (L : InterpretationLaws I P) {u p e : 𝕜} (h : P.powDefined u p) (he : e = -p) :
    P.powDefined u e ∧ P.pow u e = (P.pow u p)⁻¹ := by
  obtain ⟨h1, h2⟩ := L.shift (-1) 0 h rfl (e := e) (by rw [he]; push_cast; ring) rfl
  exact ⟨h1, by rw [h2, zpow_neg_one, zpow_zero, mul_one]⟩

/-- Where a power with a non-integer exponent `p` has a value, so has the power `p + 1/2`. -/
theorem InterpretationLaws.pow_add_half_eq_mul_sqrt [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) {u p : 𝕜}
    (h : P.powDefined u p) (hp : ¬∃ k : ℤ, p = k) :
    I.rootDefined u 2 ∧ I.root u 2 ≠ 0 ∧ P.powDefined u (p + 1 * 2⁻¹) ∧
      P.pow u (p + 1 * 2⁻¹) = P.pow u p * I.root u 2 := by
  have h0 := L.pow.ne_zero _ _ h
  have hr := H _ _ h hp
  obtain ⟨h1, h2⟩ := L.alg.add u p (1 * 2⁻¹) h (L.root_pow _ _ hr h0)
  exact ⟨hr, L.root_ne_zero hr h0, h1, by rw [h2, one_mul, L.pow_half _ h0]⟩

end OSR.Toolkit
