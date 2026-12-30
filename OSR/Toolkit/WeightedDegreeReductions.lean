module

public import OSR.FractionalPower.PrincipalValues.Transfer
public import OSR.FractionalPower.RealCounterexample
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.UndefinedWrittenResult
public import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# Lower a binomial order by expanding just one factor

A recurrence that solves for an integral by dividing by its total degree
loses its meaning at the resonant order. A different reduction lowers a
chosen binomial order without dividing by an order or a coefficient.

For a source factor `(c + d * X)^q`, shift the exponent by the integer
`−1`, then split off the two terms `c` and `d * X` as two integrals. The
other source factors are never combined or moved across a power. The
shift is valid wherever the original power is defined, including at
negative bases where the interpretation permits that order.
-/

namespace OSR.Toolkit.BinomialOrderSplitting

open OSR OSR.Calculus OSR.FractionalPower

/-- One slot in a product of expressions. -/
inductive ProductContext where
  | factor
  | left (slot : ProductContext) (other : Expr)
  | right (other : Expr) (slot : ProductContext)

/-- Replace the expression at the chosen slot, preserving the source's grouping. -/
def ProductContext.fill : ProductContext → Expr → Expr
  | .factor, F => F
  | .left C A, F => .app2 .mul (C.fill F) A
  | .right A C, F => .app2 .mul A (C.fill F)

def binomial (c d : String) (X : Expr) : Expr :=
  .app2 .add (.var c) (.app2 .mul (.var d) X)

def lowered (c d : String) (X Q : Expr) : Expr :=
  .pow (binomial c d X) (.app2 .add Q (.int (-1)))

/-- Lower the chosen power in both residuals. The second residual gains the
nonconstant monomial `X` while the two binomial coefficients remain outside. -/
def splitOrder (r : CalculusRule) (C : ProductContext) (c d : String) (X Q : Expr) : CalculusRule :=
  {r with
    id := r.id ++ "ByBinomialOrderSplitting"
    result := .app2 .add (.app2 .mul (.var c) (.var "I1")) (.app2 .mul (.var d) (.var "I2"))
    integrals := [("I1", C.fill (lowered c d X Q)), ("I2", C.fill (.app2 .mul X (lowered c d X Q)))]
    excluded := []
    offCutReal := []
    offCutComplex := []}

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}
local notation "val" => evalWithPowers I P
local notation "ok" => DefinedWithPowers I P

omit [CharZero 𝕜] in
private theorem split_product (C : ProductContext) {env : String → 𝕜} {F A B : Expr} {a b : 𝕜}
    (step : ok env F → ok env A ∧ ok env B ∧ val env F = a * val env A + b * val env B)
    (hF : ok env (C.fill F)) :
    ok env (C.fill A) ∧ ok env (C.fill B) ∧
      val env (C.fill F) = a * val env (C.fill A) + b * val env (C.fill B) := by
  induction C with
  | factor => exact step hF
  | left C R ih =>
    obtain ⟨hF, hR⟩ : ok env (C.fill F) ∧ ok env R := hF
    obtain ⟨hA, hB, he⟩ := ih hF
    refine ⟨⟨hA, hR⟩, ⟨hB, hR⟩, ?_⟩
    simp only [ProductContext.fill, evalWithPowers, he]
    ring
  | right L C ih =>
    obtain ⟨hL, hF⟩ : ok env L ∧ ok env (C.fill F) := hF
    obtain ⟨hA, hB, he⟩ := ih hF
    refine ⟨⟨hL, hA⟩, ⟨hL, hB⟩, ?_⟩
    simp only [ProductContext.fill, evalWithPowers, he]
    ring

omit [CharZero 𝕜] in
private theorem lower_factor (K : PowerDerivativeLaws I P) {env : String → 𝕜} (c d : String) (X Q : Expr)
    (hQ : Q.closed = false) (h : ok env (.pow (binomial c d X) Q)) :
    ok env (lowered c d X Q) ∧ ok env (.app2 .mul X (lowered c d X Q)) ∧
      val env (.pow (binomial c d X) Q) = env c * val env (lowered c d X Q) +
        env d * val env (.app2 .mul X (lowered c d X Q)) := by
  have hp := h.2.2.resolve_left (fun hh => by simp [hQ] at hh)
  have hL : ok env (lowered c d X Q) := ⟨h.1, ⟨h.2.1, trivial⟩, .inr (by
    simpa only [evalWithPowers, Int.cast_neg, Int.cast_one] using K.defined_add_neg_one hp)⟩
  refine ⟨hL, ⟨h.1.2.2, hL⟩, ?_⟩
  have he := (K.pow_eq_sub_one_mul (val env Q) (K.ne_zero _ _ hp))
  rw [show val env Q - 1 = val env (.app2 .add Q (.int (-1))) by simp [evalWithPowers, sub_eq_add_neg]] at he
  change val env (.pow (binomial c d X) Q) = _ at he
  rw [he]
  simp only [lowered, binomial, evalWithPowers, Int.cast_neg, Int.cast_one]
  ring

/-- The guarded split for an arbitrary field interpretation, including interpreted weight heads. -/
theorem splitOrder_reduction (K : PowerDerivativeLaws I P) (r : CalculusRule) (C : ProductContext)
    (c d : String) (X Q : Expr) (hc : isConstantCoefficient "x" ["I1", "I2"] (.var c) = true)
    (hd : isConstantCoefficient "x" ["I1", "I2"] (.var d) = true)
    (hQ : Q.closed = false)
    (hF : r.body = C.fill (.pow (binomial c d X) Q)) :
    let s := splitOrder r C c d X Q
    ReductionHoldsForAllExponents I P "x" s.conditions s.body s.result s.integrals := by
  simp only [splitOrder, hF]
  apply reductionHoldsForAllExponents_of_linear
  · simp [isLinearInIntegrals, hc, hd]
  · intro env _ v h
    obtain ⟨dA, dB, he⟩ := split_product C (lower_factor K c d X Q hQ) h
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact dA
      · exact dB
    · intro w hw
      have getVar (z : String) (hz : isConstantCoefficient "x" ["I1", "I2"] (.var z) = true) :
          z ≠ "x" ∧ z ≠ "I1" ∧ z ≠ "I2" := by
        simpa [isConstantCoefficient, Expr.varList, Bool.or_eq_true, not_or] using hz
      obtain ⟨cx, c1, c2⟩ := getVar c hc
      obtain ⟨dx, d1, d2⟩ := getVar d hd
      have w1 := hw _ (List.mem_cons_self ..)
      have w2 := hw _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      refine ⟨by simp [DefinedWithPowers], ?_⟩
      simp only [evalWithPowers, assignmentWithConstantIntegralValues, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false, c1, c2, d1, d2, ite_false, ite_true, true_or, or_true,
        Function.update_of_ne cx, Function.update_of_ne dx] at he ⊢
      simpa only [w1, w2] using he.symm

end

/-- Over ℝ the split works at every regular source point, without a guard. -/
theorem splitOrder_holds_real {r : CalculusRule} {C : ProductContext} {c d : String} {X Q : Expr}
    (hs : r.shape = .antiderivRec ∧ r.x = "x")
    (hc : isConstantCoefficient "x" ["I1", "I2"] (.var c) = true)
    (hd : isConstantCoefficient "x" ["I1", "I2"] (.var d) = true)
    (hQ : Q.closed = false)
    (hF : r.body = C.fill (.pow (binomial c d X) Q))
    (hfree : isReductionWithoutHeads (splitOrder r C c d X Q) = true) :
    (splitOrder r C c d X Q).HoldsForAllExponentsWithHeads [] .real := by
  apply holdsOffAllCutsWithHeads_real_of_holds_f hfree
  simpa only [CalculusRule.HoldsOffAllCuts, splitOrder, hs.1, hs.2] using splitOrder_reduction PowerDerivativeLaws.real r C c d X Q hc hd hQ hF

/-- The same split over ℂ, using the original principal values of the source powers. -/
theorem splitOrder_holds_complex {r : CalculusRule} {C : ProductContext} {c d : String} {X Q : Expr}
    (hs : r.shape = .antiderivRec ∧ r.x = "x")
    (hc : isConstantCoefficient "x" ["I1", "I2"] (.var c) = true)
    (hd : isConstantCoefficient "x" ["I1", "I2"] (.var d) = true)
    (hQ : Q.closed = false)
    (hF : r.body = C.fill (.pow (binomial c d X) Q))
    (hfree : isReductionWithoutHeads (splitOrder r C c d X Q) = true)
    (hcut : (splitOrder r C c d X Q).hasNoConstantBases = true) :
    (splitOrder r C c d X Q).HoldsForAllExponentsWithHeads [] .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads hcut
  apply holdsOffAllCutsWithHeads_complex_of_holds_f hfree
  simpa only [CalculusRule.HoldsOffAllCuts, splitOrder, hs.1, hs.2] using splitOrder_reduction PowerDerivativeLaws.complex r C c d X Q hc hd hQ hF

end OSR.Toolkit.BinomialOrderSplitting


/-!
# Concrete witnesses near one for denominator refutations

The monomial and two binomials used in the witnesses have positive
real values at one. Over ℂ their corresponding bases lie in the slit plane.
These neighborhood facts let the refutations concentrate on the written
constant denominator instead of redoing the local domain argument.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Positive real bases in a common neighborhood. -/
theorem real_bases_near_one (n : ℕ) :
    ∀ᶠ v : ℝ in 𝓝 1, 0 < v ∧ 0 < 1 + v ^ n ∧ 0 < 2 + v ^ n := by
  have h : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := Ioi_mem_nhds one_pos
  filter_upwards [h] with v hv
  exact ⟨hv, by positivity, by positivity⟩

/-- The same local bases over the principal complex slit plane. -/
theorem complex_bases_near_one (n : ℕ) :
    ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane ∧ 1 + v ^ n ∈ Complex.slitPlane ∧ 2 + v ^ n ∈ Complex.slitPlane := by
  have h : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
  have h₁ : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ^ n ∈ Complex.slitPlane :=
    (show ContinuousAt (fun v : ℂ => 1 + v ^ n) 1 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  have h₂ : ∀ᶠ v : ℂ in 𝓝 1, 2 + v ^ n ∈ Complex.slitPlane :=
    (show ContinuousAt (fun v : ℂ => 2 + v ^ n) 1 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  exact h.and (h₁.and h₂)

/-- Simplify the principal-domain conditions and evaluations used by the exact witnesses. -/
macro "complex_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    Complex.cpow_natCast, Complex.cpow_neg_one, Complex.div_re, Complex.div_im,
    Complex.normSq_apply, assignmentWithIntegralValues, List.lookup, List.head!])

end OSR.Toolkit
