module

public import OSR.Toolkit.PolynomialHead
public import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section
noncomputable section

/-!
# Splitting a quadratic order with a polynomial weight

The witness model assigns the polynomial slot the constant 1 without
silently assigning values to unrelated auxiliary coefficient functions.
The order split itself needs no assumptions on the value of the weight.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower BinomialOrderSplitting

/-- Interpret `Pq` as the constant one, and leave unrelated functions undefined. -/
def polynomialWeightOne (𝕜 : Type) [Field 𝕜] : HeadInterpretation 𝕜 :=
  { polynomialsEqualOne 𝕜 with fnDefined := fun f _ => f = "Pq" }

theorem polynomialWeightOne_admits_real : (polynomialWeightOne ℝ).Admits HeadSemantics.real [Heads.isPolynomial] := by
  intro k hk m hm
  obtain rfl := List.mem_singleton.1 hk
  obtain rfl := Option.some.inj hm
  exact fun _ _ => .rfl

theorem polynomialWeightOne_admits_complex : (polynomialWeightOne ℂ).Admits HeadSemantics.complex [Heads.isPolynomial] := by
  intro k hk m hm
  obtain rfl := List.mem_singleton.1 hk
  obtain rfl := Option.some.inj hm
  exact fun _ _ => .rfl

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}
local notation "val" => evalWithPowers I P
local notation "ok" => DefinedWithPowers I P

/-- Split the quadratic power in both residuals; retain the original weight and every selector. -/
theorem splitOrder_holds_for_quadratic_with_weight (K : PowerDerivativeLaws I P) (r : CalculusRule) (W : Expr)
    (hF : r.body = .app2 .mul W (.pow (binomial "a" "b" (.pow (.var "x") (.int 2))) (.var "p"))) :
    let s := splitOrder r (.right W .factor) "a" "b" (.pow (.var "x") (.int 2)) (.var "p")
    ReductionHoldsForAllExponents I P "x" s.conditions s.body s.result s.integrals := by
  simp only [splitOrder, hF, ProductContext.fill]
  apply reductionHoldsForAllExponents_of_linear (by rfl)
  intro env _ x h
  let X := (.var "x" : Expr).pow (.int 2)
  let B := binomial "a" "b" X
  let V := lowered "a" "b" X (.var "p")
  let U := Function.update env "x" x
  have hW : ok U W := h.1
  have hB : ok U B := h.2.1
  have hp : P.powDefined (val U B) (env "p") := by
    simpa [DefinedWithPowers, Expr.closed, evalWithPowers, U] using h.2.2.2
  have hV : ok U V := by
    exact ⟨hB, ⟨trivial, trivial⟩, .inr (by simpa [evalWithPowers, U] using K.defined_add_neg_one hp)⟩
  have hX : ok U X := hB.2.2
  have he := K.pow_eq_sub_one_mul (env "p") (K.ne_zero _ _ hp)
  rw [show env "p" - 1 = val U (.app2 .add (.var "p") (.int (-1))) by simp [evalWithPowers, U, sub_eq_add_neg]] at he
  change P.pow (val U B) (env "p") = val U V * val U B at he
  have hvB : val U B = env "a" + env "b" * val U X := by simp [B, binomial, evalWithPowers, U]
  rw [hvB] at he
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨hW, hV⟩
    · exact ⟨hW, hX, hV⟩
  · intro w hw
    have h1 := hw _ (List.mem_cons_self ..)
    have h2 := hw _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine ⟨by simp [DefinedWithPowers], ?_⟩
    simp only [assignmentWithConstantIntegralValues, evalWithPowers, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false, String.reduceEq, ite_false, ite_true,
      false_or, Function.update_of_ne (by decide : "p" ≠ "x")] at h1 h2 ⊢
    change w "I1" = val U W * val U V at h1
    change w "I2" = val U W * (val U X * val U V) at h2
    change env "a" * w "I1" + env "b" * w "I2" = val U W * P.pow (val U B) (env "p")
    rw [h1, h2, hvB, he]
    ring

end

end OSR.Toolkit
