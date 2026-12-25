module

public import CoreV2Proto.Heads.Polynomial

@[expose] public section

/-!
# Core v2 prototype: worked rules, proofs and must-fail tests

Each rule is a real Rubi rule in the core v2 form.  The statements are
`RuleV2.HoldsReal` (v1 integer-exponent semantics, over ℝ); core v2 states
the same rules under `fractional_powers/1` as well.

1. Rubi 9.1 #12, `Int[a u, x] → a Int[u, x]`: `u` is a **function
   metavariable** (`fn "u" [x]`), so the rule is proved for every function,
   not only for constants.  Its guard `Not[MatchQ[u, b_ v_ /; FreeQ[b, x]]]`
   only steers Rubi and has no meaning on values: it is read as satisfied.
2. A false variant, `Int[a u] → a² Int[u]`, is **refuted**: a function
   metavariable does not make a statement vacuous.
3. Rubi 1.1.1.5 #3, `Int[Px (a+b x)^m (c+d x)^n] → Int[PolynomialQuotient[Px,
   a+b x, x] (a+b x)^(m+1) (c+d x)^n]` when `PolyQ[Px, x]` and the remainder
   is zero: **one theorem for a polynomial of any degree**, as Rubi states
   it.  The degenerate divisor `a = b = 0` needs no extra condition: the
   remainder is undefined there, so the condition `EqQ[remainder, 0]` fails.
-/

namespace OSR.CoreV2.Examples

open OSR OSR.CoreV2 OSR.CoreV2.Heads Filter Topology

/-! ## Expression helpers -/

abbrev variableX : Expr := .var "x"
abbrev namedVariable (n : String) : Expr := .var n
abbrev sumExpression (a b : Expr) : Expr := .app2 .add a b
abbrev productExpression (a b : Expr) : Expr := .app2 .mul a b

/-! ## 1. Function metavariables: Rubi 9.1 #12 -/

/-- `Int[a u, x] → a Int[u, x]`, `u` any function of `variableX`. -/
def constantFactorRule : RuleV2 where
  x := "x"
  body := productExpression (namedVariable "a") (.fn "u" [variableX])
  result := productExpression (namedVariable "a") (namedVariable "I1")
  integrals := [("I1", .fn "u" [variableX])]

theorem constantFactorRule_holds : constantFactorRule.HoldsReal [] := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  intro env _ t hF
  refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · -- the residual integrand is defined wherever the integrand is
    simp only [constantFactorRule, List.mem_singleton, forall_eq]
    filter_upwards [hF] with w hw
    simpa [constantFactorRule, Defined, DefinedList, evalList] using hw
  · simp [constantFactorRule, Defined, Rubi.rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy.sharedSampleAssignment]
  · have h := (hΦ ("I1", .fn "u" [variableX]) (by simp [constantFactorRule])).const_mul (env "a")
    simp only [constantFactorRule, eval, evalList, Rubi.rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy.sharedSampleAssignment, List.map_cons, List.map_nil] at h ⊢
    convert h using 1
    · funext w; simp
    · simp

/-! ## 2. Must fail: a false rule with a function metavariable -/

/-- `Int[a u, x] → a² Int[u, x]`: false (take `a = 2`, `u = 1`). -/
def constantFactorRuleWithSquaredFactor : RuleV2 where
  x := "x"
  body := productExpression (namedVariable "a") (.fn "u" [variableX])
  result := productExpression (productExpression (namedVariable "a") (namedVariable "a")) (namedVariable "I1")
  integrals := [("I1", .fn "u" [variableX])]

/-- The extension with `u = 1` everywhere. -/
noncomputable def everyFunctionIsOne : Ext ℝ := { Ext.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

theorem constantFactorRuleWithSquaredFactor_not_holds : ¬ constantFactorRuleWithSquaredFactor.HoldsReal [] := by
  rintro ⟨-, h⟩
  have h' := h everyFunctionIsOne (by simp [Ext.Admits])
    (fun n => if n = "a" then 2 else 0) (by simp [constantFactorRuleWithSquaredFactor]) 0
    (Eventually.of_forall fun _ => by
      simp [constantFactorRuleWithSquaredFactor, Defined, DefinedList, everyFunctionIsOne, Interp2.real])
  -- the antiderivative `Φ v = v` of `u = 1`
  have hd := (h'.2 (fun _ w => w) (by
    intro i hi
    simp only [constantFactorRuleWithSquaredFactor, List.mem_singleton] at hi
    subst hi
    simpa [eval, evalList, everyFunctionIsOne, Interp2.real] using hasDerivAt_id' (0 : ℝ))).2
  simp only [constantFactorRuleWithSquaredFactor, eval, evalList, Rubi.rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy.sharedSampleAssignment, List.map_cons, List.map_nil] at hd
  -- the result `a² Φ` has derivative `4` at `0`, the integrand `a u` is `2` there
  have h4 : HasDerivAt (fun w : ℝ => (2 : ℝ) * 2 * w) ((2 : ℝ) * 2) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul ((2 : ℝ) * 2)
  have := hd.unique (by convert h4 using 1; funext w; simp)
  simp [everyFunctionIsOne, Interp2.real] at this

/-! ## 3. Polynomial schema: Rubi 1.1.1.5 #3 -/

/-- `Px`, a function metavariable read as a polynomial by `PolyQ`. -/
abbrev polynomialPx : Expr := .fn "Px" [variableX]
/-- `a + b x`. -/
abbrev aPlusBTimesX : Expr := sumExpression (namedVariable "a") (productExpression (namedVariable "b") variableX)
/-- `PolynomialQuotient[Px, a + b x, x]`. -/
abbrev quotientOfPxByLinear : Expr := .bind quotientSymbol "x" [polynomialPx, aPlusBTimesX] [variableX]
/-- `PolynomialRemainder[Px, a + b x, x]`. -/
abbrev remainderOfPxByLinear : Expr := .bind remainderSymbol "x" [polynomialPx, aPlusBTimesX] [variableX]

/-- The rule as Rubi states it. -/
def polynomialDivisionRule : RuleV2 where
  x := "x"
  body := productExpression (productExpression polynomialPx (.pow aPlusBTimesX (namedVariable "m"))) (.pow (sumExpression (namedVariable "c") (productExpression (namedVariable "d") variableX)) (namedVariable "n"))
  result := namedVariable "I1"
  conditions := [.pred polyQSymbol "x" [polynomialPx] [], .pred identitySymbol "x" [remainderOfPxByLinear, .int 0] []]
  integrals := [("I1", productExpression (productExpression quotientOfPxByLinear (.pow aPlusBTimesX (sumExpression (namedVariable "m") (.int 1))))
    (.pow (sumExpression (namedVariable "c") (productExpression (namedVariable "d") variableX)) (namedVariable "n")))]

/-- The heads the rule uses, with their registered meanings. -/
noncomputable def polynomialDivisionRuleHeads : List HeadSemantics := [polyQ, identity, quotient, remainder]

theorem polynomialDivisionRuleHeads_allHeadsHaveMeaning : AllHeadsHaveMeaning HeadSemantics.real polynomialDivisionRuleHeads := by
  simp [AllHeadsHaveMeaning, polynomialDivisionRuleHeads, polyQ, identity, quotient, remainder, polyQSymbol, identitySymbol,
    quotientSymbol, remainderSymbol]

/-- `(a+bv)^(k+1) = (a+bv)^k (a+bv)` where the power is defined. -/
theorem zpow_add_one_of_ne_zero_of_neg (u : ℝ) (k : ℤ) (h : k < 0 → u ≠ 0) : u ^ (k + 1) = u ^ k * u := by
  by_cases hu : u = 0
  · have hk : 0 ≤ k := not_lt.1 fun hk => h hk hu
    subst hu
    rw [zero_zpow _ (by omega), mul_zero]
  · exact zpow_add_one₀ hu k

theorem polynomialDivisionRule_holds : polynomialDivisionRule.HoldsReal polynomialDivisionRuleHeads := by
  refine ⟨polynomialDivisionRuleHeads_allHeadsHaveMeaning, fun E hE => ?_⟩
  have hax : ¬ ("a" = "x") := by decide
  have hbx : ¬ ("b" = "x") := by decide
  have hcx : ¬ ("c" = "x") := by decide
  have hdx : ¬ ("d" = "x") := by decide
  have hmx : ¬ ("m" = "x") := by decide
  have hnx : ¬ ("n" = "x") := by decide
  -- the meanings `E` must give the four heads
  have hP := hE polyQ (by simp [polynomialDivisionRuleHeads]) _ rfl
  have hI := hE identity (by simp [polynomialDivisionRuleHeads]) _ rfl
  have hQ := hE quotient (by simp [polynomialDivisionRuleHeads]) _ rfl
  have hR := hE remainder (by simp [polynomialDivisionRuleHeads]) _ rfl
  simp only [Ext.Gives, polyQ, identity, quotient, remainder, polyQMeaning, identityMeaning,
    quotientMeaning, remainderMeaning] at hP hI hQ hR
  intro env hc t hF
  simp only [polynomialDivisionRule, List.mem_cons,
    List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨⟨-, hpoly⟩, ⟨-, hzero⟩⟩ := hc
  simp only [Interp2.real, evalBodiesAsFunctions, evalList, DefinedList, eval, Defined,
    Function.update_self, Function.update_apply, true_and, and_true, hax, hbx, ite_false]
    at hpoly hzero
  simp only [hP] at hpoly
  simp only [hI] at hzero
  -- `Px` is a polynomial `p`; the divisor is `q = a + b X`, not zero
  set Pf : PartialFunction ℝ := ⟨fun v => E.fn "Px" [v], fun v => E.fnDefined "Px" [v]⟩ with hPf
  set Lf : PartialFunction ℝ := ⟨fun v => env "a" + env "b" * v, fun _ => True⟩ with hLf
  obtain ⟨p, hp⟩ := hpoly
  set q : Polynomial ℝ := Polynomial.C (env "a") + Polynomial.C (env "b") * Polynomial.X with hq
  have hPp : polynomialOfFunction Pf = p := polynomialOfFunction_eq hp
  have hLq : polynomialOfFunction Lf = q := polynomialOfFunction_eq fun v => by simp [hLf, hq]
  have hLpoly : IsPolynomialFunction Lf := ⟨q, fun v => by simp [hLf, hq]⟩
  -- the remainder is defined, so the divisor is not the zero polynomial
  have hq0 : q ≠ 0 := by
    have h0 := ((hR _ _).2.1 (hzero 0).1).2.2
    rwa [hLq] at h0
  -- the remainder is zero
  have hrem : p % q = 0 := by
    apply Polynomial.funext
    intro v
    obtain ⟨-, -, hv⟩ := hzero v
    rw [(hR _ _).1] at hv
    simpa [hPp, hLq] using hv
  have hdiv : ∀ v, p.eval v = (env "a" + env "b" * v) * (p / q).eval v := by
    intro v
    have h := EuclideanDomain.div_add_mod p q
    rw [hrem, add_zero] at h
    conv_lhs => rw [← h]
    simp [hq]
  -- where the integrand is defined, so is the residual integrand, with the same value
  have key : ∀ w, Defined (Interp2.real E) (Function.update env "x" w) polynomialDivisionRule.body →
      Defined (Interp2.real E) (Function.update env "x" w) (polynomialDivisionRule.integrals.head!).2 ∧
      eval (Interp2.real E) (Function.update env "x" w) (polynomialDivisionRule.integrals.head!).2 =
        eval (Interp2.real E) (Function.update env "x" w) polynomialDivisionRule.body := by
    intro w hw
    simp only [polynomialDivisionRule, List.head!_cons, Interp2.real, FieldInterpretation.real, Defined,
      DefinedList, eval, evalList, evalBodiesAsFunctions, Function.update_self,
      Function.update_apply, hax, hbx, hcx, hdx, hmx, hnx, ite_false, true_and, and_true] at hw ⊢
    obtain ⟨⟨-, k, hk, hk0⟩, j, hj, hj0⟩ := hw
    have hk1 : intValue? (env "m" + ((1 : ℤ) : ℝ)) = some (k + 1) :=
      (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hk]; push_cast; ring)
    rw [(hQ _ _).2, hk1]
    refine ⟨⟨⟨⟨⟨p, hp⟩, hLpoly, ?_⟩, k + 1, rfl, fun hk' => hk0 (by omega)⟩, j, hj, hj0⟩, ?_⟩
    · show polynomialOfFunction Lf ≠ 0
      rw [hLq]
      exact hq0
    · rw [(hQ _ _).1]
      show Polynomial.eval w (polynomialOfFunction Pf / polynomialOfFunction Lf) * _ * _ = E.fn "Px" [w] * _ * _
      rw [hPp, hLq, hk, hj]
      dsimp only
      rw [show E.fn "Px" [w] = p.eval w from (hp w).2, hdiv w, zpow_add_one_of_ne_zero_of_neg _ _ hk0]
      ring
  have hFt := hF.self_of_nhds
  refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · intro i hi
    simp only [polynomialDivisionRule, List.mem_singleton] at hi
    subst hi
    filter_upwards [hF] with w hw
    exact (key w hw).1
  · simp [polynomialDivisionRule, Defined]
  · have h := hΦ (polynomialDivisionRule.integrals.head!) (by simp [polynomialDivisionRule])
    have hx : polynomialDivisionRule.x = "x" := rfl
    rw [hx, (key t hFt).2] at h
    convert h using 1
    · funext w
      simp [polynomialDivisionRule, Rubi.rubi01_01_01_02Version4_16Rule003OneOverTwoLinearsExpansionCopy.sharedSampleAssignment, eval]
    · rfl

end OSR.CoreV2.Examples
