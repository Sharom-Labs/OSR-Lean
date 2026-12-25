module

public import OSR.Toolkit.BinomialExpansion
public import OSR.Toolkit.PolynomialReduction

@[expose] public section

/-!
# Rules that multiply out or divide polynomials

* `∫ C p dx = ∫ C Σₖ Coeff(p, k) x^k dx`, with `k` from 0 to the degree of the polynomial `p`, for
  any other factors `C`;
* `∫ p/d dx = ∫ (q + r/d) dx` with the quotient `q` and the remainder `r` of `p` by `d`.

The degree of the polynomial 0, the upper limit of the sum, is not defined.  So `p` must
not be the polynomial 0.  That follows if `p` is a product of powers with symbolic exponents,
because the integrand is defined; otherwise it is a condition of the rule (`Expr.polynomialDegree`).

* `Expr.isPolynomial cs e`: `e` is a polynomial in `x` if the conditions `cs` hold;
* `coefficient_sum_read`: the sum over the coefficients is defined and has the value of `e`;
* `IsCoefficientExpansion r`, `IsPolynomialDivision r`: the rule `r` has one of the forms above;
* `holdsForAllExponentsWithHeads_real_of_coefficient_expansion` and its siblings: `r` holds.
-/

namespace OSR

/-- The condition that `f(x)` is a polynomial in `x`. -/
def polynomialCondition (f : String) : Condition :=
  .pred ⟨"rubi1", "PolyQ"⟩ "x" (.cons (.fn f (.cons (.var "x") .nil)) .nil) .nil

/-- The degree of the polynomial `e` in `x`. -/
def Expr.polynomialDegree (e : Expr) : Expr :=
  .bind ⟨"rubi1", "Expon"⟩ "x" (.cons e .nil) .nil

/-- `Σₖ Coeff(e, k) x^k`, with `k` from 0 to the degree of `e`. -/
def Expr.coefficientSum (e : Expr) : Expr :=
  .bind ⟨"arith1", "sum"⟩ "k"
    (.cons (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.cons e .nil) (.cons (.var "k") .nil))
      (.pow (.var "x") (.var "k"))) .nil)
    (.cons (.int 0) (.cons e.polynomialDegree .nil))

/-- The part `e` of `Expr.coefficientSum e`. -/
def Expr.summedPolynomial : Expr → Expr
  | .bind _ _ (.cons (.app2 .mul (.bind _ _ (.cons e _) _) _) _) _ => e
  | _ => .int 0

/-- `q + r d⁻¹` with the quotient `q` and the remainder `r` of `e` by `d`. -/
def Expr.quotientAndRemainder (e d : Expr) : Expr :=
  .app2 .add
    (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.cons e (.cons d .nil)) (.cons (.var "x") .nil))
    (.app2 .mul
      (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.cons e (.cons d .nil)) (.cons (.var "x") .nil))
      (.pow d (.int (-1))))

/-- The parts `e` and `d` of a quotient `e d⁻¹`. -/
def Expr.quotientParts : Expr → Expr × Expr
  | .app2 .mul e (.pow d _) => (e, d)
  | _ => (.int 0, .int 0)

/-- `e` is a polynomial in `x` if the conditions `cs` hold.  The variable `k` doesn't occur
in it. -/
def Expr.isPolynomial (cs : List Condition) : Expr → Bool
  | .var y => decide (y ≠ "k")
  | .int _ => true
  | .const _ => true
  | .app1 .neg a => a.isPolynomial cs
  | .app2 .add a b => a.isPolynomial cs && b.isPolynomial cs
  | .app2 .sub a b => a.isPolynomial cs && b.isPolynomial cs
  | .app2 .mul a b => a.isPolynomial cs && b.isPolynomial cs
  | .pow a (.int z) => decide (0 ≤ z) && a.isPolynomial cs
  | .pow a (.var m) =>
    decide (m ≠ "x" ∧ m ≠ "k") && (Toolkit.naturalExponent cs m && a.isPolynomial cs)
  | .fn f (.cons (.var y) .nil) =>
    decide (y = "x") && cs.any fun c => decide (c = polynomialCondition f)
  | _ => false

/-- A product of powers with symbolic exponents: it is not 0 where it is defined. -/
def Expr.isProductOfPowers : Expr → Bool
  | .app2 .mul a b => a.isProductOfPowers && b.isProductOfPowers
  | .pow _ (.var _) => true
  | _ => false

end OSR

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The values of `e` are those of the polynomial `p` in `x`, whatever `x` and `k` are.  The other
variables have the values that `env` gives them. -/
def ReadsAs (I : FieldInterpretation 𝕜) (env : String → 𝕜) (e : Expr) (p : Polynomial 𝕜) : Prop :=
  ∀ ρ : String → 𝕜, (∀ y, y ≠ "x" → y ≠ "k" → ρ y = env y) →
    Defined I ρ e ∧ eval I ρ e = p.eval (ρ "x")

/-- `Expr.isPolynomial` says what it should. -/
theorem exists_reads_as [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) {cs : List Condition}
    (hP : (∃ f, polynomialCondition f ∈ cs) → I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    {env : String → 𝕜} (hc : ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) {e : Expr}
    (h : e.isPolynomial cs = true) : ∃ p : Polynomial 𝕜, ReadsAs I env e p := by
  induction e with
  | var y =>
    by_cases hy : y = "x"
    · subst hy
      exact ⟨.X, fun ρ _ => ⟨trivial, Polynomial.eval_X.symm⟩⟩
    · exact ⟨.C (env y), fun ρ hρ =>
        ⟨trivial, (hρ y hy (of_decide_eq_true h)).trans Polynomial.eval_C.symm⟩⟩
  | int z => exact ⟨.C (z : 𝕜), fun ρ _ => ⟨trivial, Polynomial.eval_C.symm⟩⟩
  | const c => cases c; exact ⟨.C I.pi, fun ρ _ => ⟨trivial, Polynomial.eval_C.symm⟩⟩
  | app1 o a ih =>
    cases o with
    | neg =>
      obtain ⟨p, hp⟩ := ih h
      exact ⟨-p, fun ρ hρ => ⟨(hp ρ hρ).1, by
        rw [Polynomial.eval_neg, ← (hp ρ hρ).2]; rfl⟩⟩
    | _ => exact absurd h Bool.false_ne_true
  | app2 o a b iha ihb =>
    cases o with
    | add =>
      have h' : (a.isPolynomial cs && b.isPolynomial cs) = true := h
      rw [Bool.and_eq_true] at h'
      obtain ⟨p, hp⟩ := iha h'.1
      obtain ⟨q, hq⟩ := ihb h'.2
      exact ⟨p + q, fun ρ hρ => ⟨⟨(hp ρ hρ).1, (hq ρ hρ).1⟩, by
        rw [Polynomial.eval_add, ← (hp ρ hρ).2, ← (hq ρ hρ).2]; rfl⟩⟩
    | sub =>
      have h' : (a.isPolynomial cs && b.isPolynomial cs) = true := h
      rw [Bool.and_eq_true] at h'
      obtain ⟨p, hp⟩ := iha h'.1
      obtain ⟨q, hq⟩ := ihb h'.2
      exact ⟨p - q, fun ρ hρ => ⟨⟨(hp ρ hρ).1, (hq ρ hρ).1⟩, by
        rw [Polynomial.eval_sub, ← (hp ρ hρ).2, ← (hq ρ hρ).2]; rfl⟩⟩
    | mul =>
      have h' : (a.isPolynomial cs && b.isPolynomial cs) = true := h
      rw [Bool.and_eq_true] at h'
      obtain ⟨p, hp⟩ := iha h'.1
      obtain ⟨q, hq⟩ := ihb h'.2
      exact ⟨p * q, fun ρ hρ => ⟨⟨(hp ρ hρ).1, (hq ρ hρ).1⟩, by
        rw [Polynomial.eval_mul, ← (hp ρ hρ).2, ← (hq ρ hρ).2]; rfl⟩⟩
    | _ => exact absurd h Bool.false_ne_true
  | pow a e iha _ =>
    cases e with
    | int z =>
      have h' : (decide (0 ≤ z) && a.isPolynomial cs) = true := h
      rw [Bool.and_eq_true] at h'
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (of_decide_eq_true h'.1)
      obtain ⟨p, hp⟩ := iha h'.2
      refine ⟨p ^ n, fun ρ hρ => ?_⟩
      obtain ⟨h₁, h₂⟩ := pow_nat_read (I := I) (ρ := ρ) (e := .int (n : ℤ)) n
        (Int.cast_natCast n) trivial (hp ρ hρ).1
      exact ⟨h₁, by rw [h₂, (hp ρ hρ).2, Polynomial.eval_pow]⟩
    | var m =>
      have h' : (decide (m ≠ "x" ∧ m ≠ "k") &&
        (naturalExponent cs m && a.isPolynomial cs)) = true := h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h'
      obtain ⟨hx, hk⟩ := of_decide_eq_true h'.1
      obtain ⟨n, hn⟩ := exists_nat_of_natural_exponent L hc h'.2.1
      obtain ⟨p, hp⟩ := iha h'.2.2
      refine ⟨p ^ n, fun ρ hρ => ?_⟩
      obtain ⟨h₁, h₂⟩ := pow_nat_read (I := I) (ρ := ρ) (e := .var m) n
        ((hρ m hx hk).trans hn) trivial (hp ρ hρ).1
      exact ⟨h₁, by rw [h₂, (hp ρ hρ).2, Polynomial.eval_pow]⟩
    | _ => exact absurd h Bool.false_ne_true
  | fn f a _ =>
    cases a with
    | cons b c =>
      cases b with
      | var y =>
        cases c with
        | nil =>
          have h' : (decide (y = "x") &&
            cs.any fun c => decide (c = polynomialCondition f)) = true := h
          rw [Bool.and_eq_true] at h'
          have hf := mem_of_any h'.2
          obtain ⟨p, hp⟩ := (hP ⟨_, hf⟩ _ _).1 (hc _ hf).2.2
          refine ⟨p, fun ρ _ => ?_⟩
          rw [of_decide_eq_true h'.1]
          have h₂ : DefinedWithPowers I P (Function.update env "x" (ρ "x"))
              (.fn f (.cons (.var "x") .nil)) ∧
            evalWithPowers I P (Function.update env "x" (ρ "x")) (.fn f (.cons (.var "x") .nil)) =
              p.eval (ρ "x") := hp (ρ "x")
          refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, ?_⟩
          · simpa [evalWithPowers, evalArgumentsWithPowers, eval, evalArguments] using h₂.1.2
          · simpa [evalWithPowers, evalArgumentsWithPowers, eval, evalArguments] using h₂.2
        | _ => exact absurd h Bool.false_ne_true
      | _ => exact absurd h Bool.false_ne_true
    | _ => exact absurd h Bool.false_ne_true
  | _ => exact absurd h Bool.false_ne_true

/-- A product of powers with symbolic exponents is not 0 where it is defined. -/
theorem ne_zero_of_is_product_of_powers (L : PolynomialLawsNearPoint I P) {cs : List Condition} {ρ : String → 𝕜}
    (hρ : ∀ m, naturalExponent cs m = true → m ≠ "x" → ∃ N : ℕ, ρ m = N) {e : Expr}
    (h : e.isPolynomial cs = true) (h' : e.isProductOfPowers = true) (hd : DefinedWithPowers I P ρ e) :
    evalWithPowers I P ρ e ≠ 0 := by
  induction e with
  | app2 o a b iha ihb =>
    cases o with
    | mul =>
      have h₁ : (a.isPolynomial cs && b.isPolynomial cs) = true := h
      have h₂ : (a.isProductOfPowers && b.isProductOfPowers) = true := h'
      rw [Bool.and_eq_true] at h₁ h₂
      exact mul_ne_zero (iha h₁.1 h₂.1 hd.1) (ihb h₁.2 h₂.2 hd.2)
    | _ => exact absurd h' Bool.false_ne_true
  | pow a e _ _ =>
    cases e with
    | var m =>
      have h₁ : (decide (m ≠ "x" ∧ m ≠ "k") &&
        (naturalExponent cs m && a.isPolynomial cs)) = true := h
      rw [Bool.and_eq_true, Bool.and_eq_true] at h₁
      obtain ⟨N, hN⟩ := hρ m h₁.2.1 (of_decide_eq_true h₁.1).1
      have h₂ : evalWithPowers I P ρ a ≠ 0 := by
        rcases hd.2.2 with ⟨h₃, -⟩ | h₃
        · exact absurd h₃ Bool.false_ne_true
        · exact L.pow.ne_zero _ _ h₃
      change P.pow (evalWithPowers I P ρ a) (ρ m) ≠ 0
      rw [hN, ← Int.cast_natCast, L.pow.pow_int]
      exact zpow_ne_zero _ h₂
    | _ => exact absurd h' Bool.false_ne_true
  | _ => exact absurd h' Bool.false_ne_true

/-! ### The values -/

/-- The function of `x` that a head reads from `e`. -/
def bodyFunction (I : FieldInterpretation 𝕜) (ρ : String → 𝕜) (e : Expr) : PartialFunction 𝕜 :=
  ⟨fun v => eval I (Function.update ρ "x" v) e, fun v => Defined I (Function.update ρ "x" v) e⟩

theorem body_function_read {env ρ : String → 𝕜} {e : Expr} {p : Polynomial 𝕜}
    (h : ReadsAs I env e p) (hρ : ∀ y, y ≠ "x" → y ≠ "k" → ρ y = env y) (v : 𝕜) :
    (bodyFunction I ρ e).dom v ∧ (bodyFunction I ρ e).val v = p.eval v := by
  have h₁ := h (Function.update ρ "x" v) fun y hx hk =>
    (Function.update_of_ne hx _ _).trans (hρ y hx hk)
  rw [Function.update_self] at h₁
  exact h₁

/-- **The sum over the coefficients of a polynomial** other than 0 has its value. -/
theorem coefficient_sum_read [CharZero 𝕜] (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) (hS : I.ext.GivesMeaning finiteSum.sym finiteSumMeaning)
    {env ρ : String → 𝕜} {e : Expr} {p : Polynomial 𝕜} (h : ReadsAs I env e p)
    (hρ : ∀ y, y ≠ "x" → y ≠ "k" → ρ y = env y) (h0 : p ≠ 0) :
    DefinedWithPowers I P ρ e.coefficientSum ∧ evalWithPowers I P ρ e.coefficientSum = p.eval (ρ "x") := by
  have hq : ∀ ρ' : String → 𝕜, (∀ y, y ≠ "x" → y ≠ "k" → ρ' y = env y) →
      IsPolynomialFunction (bodyFunction I ρ' e) ∧ polynomialOfFunction (bodyFunction I ρ' e).val = p := fun ρ' hρ' =>
    ⟨⟨p, body_function_read h hρ'⟩, polynomialOfFunction_eq fun v => (body_function_read h hρ' v).2⟩
  let b : Expr := .app2 .mul
    (.bind ⟨"rubi1", "Coeff"⟩ "x" (.cons e .nil) (.cons (.var "k") .nil))
    (.pow (.var "x") (.var "k"))
  let f : PartialFunction 𝕜 := ⟨fun v => eval I (Function.update ρ "k" v) b,
    fun v => Defined I (Function.update ρ "k" v) b⟩
  have key : ∀ i < p.natDegree + 1,
      f.dom (i : 𝕜) ∧ f.val (i : 𝕜) = p.coeff i * ρ "x" ^ i := by
    intro i _
    have hki : Function.update ρ "k" (i : 𝕜) "k" = i := Function.update_self _ _ _
    have hxi : Function.update ρ "k" (i : 𝕜) "x" = ρ "x" :=
      Function.update_of_ne (by decide) _ _
    obtain ⟨h₁, h₂⟩ := hq (Function.update ρ "k" (i : 𝕜)) fun y hx hk =>
      (Function.update_of_ne hk _ _).trans (hρ y hx hk)
    obtain ⟨c₁, c₂⟩ := coefficient_head_eq_polynomial_coeff hC h₁ i hki
    obtain ⟨p₁, p₂⟩ := pow_nat_read (I := I) (ρ := Function.update ρ "k" (i : 𝕜)) (a := .var "x")
      (e := .var "k") i hki trivial trivial
    refine ⟨⟨⟨⟨trivial, trivial⟩, ⟨⟨0, (body_function_read h (fun y hx hk =>
      (Function.update_of_ne hk _ _).trans (hρ y hx hk)) 0).1⟩, trivial⟩, c₁⟩, p₁⟩, ?_⟩
    change I.ext.bind polynomialCoefficient.sym [(bodyFunction I (Function.update ρ "k" (i : 𝕜)) e).val]
        [Function.update ρ "k" (i : 𝕜) "k"] *
      eval I (Function.update ρ "k" (i : 𝕜)) (.pow (.var "x") (.var "k")) = _
    rw [c₂, p₂, h₂]
    change p.coeff i * Function.update ρ "k" (i : 𝕜) "x" ^ i = _
    rw [hxi]
  obtain ⟨g₁, g₂⟩ := hq ρ hρ
  have d₁ : DefinedWithPowers I P ρ e.polynomialDegree :=
    ⟨trivial, ⟨⟨0, (body_function_read h hρ 0).1⟩, trivial⟩,
      (hX.2 [bodyFunction I ρ e] []).2 ⟨g₁, by rw [g₂]; exact h0⟩⟩
  have d₂ : evalWithPowers I P ρ e.polynomialDegree = p.natDegree := by
    change I.ext.bind polynomialDegree.sym [(bodyFunction I ρ e).val] [] = _
    rw [exponent_head_eq_natDegree hX, g₂]
  have s := finiteSum_head_eq_sum_range hS (f := f) (b := (p.natDegree : 𝕜)) (p.natDegree + 1) (by push_cast; ring)
    (fun i => p.coeff i * ρ "x" ^ i) key
  have a : evalArgumentsWithPowers I P ρ (.cons (.int 0) (.cons e.polynomialDegree .nil)) =
      [0, (p.natDegree : 𝕜)] := by
    change [((0 : ℤ) : 𝕜), evalWithPowers I P ρ e.polynomialDegree] = _
    rw [d₂, Int.cast_zero]
  refine ⟨⟨⟨trivial, d₁, trivial⟩, ⟨⟨((0 : ℕ) : 𝕜), (key 0 (by omega)).1⟩, trivial⟩, ?_⟩, ?_⟩
  · change I.ext.bindDefined finiteSum.sym [f]
      (evalArgumentsWithPowers I P ρ (.cons (.int 0) (.cons e.polynomialDegree .nil)))
    rw [a]
    exact s.1
  · change I.ext.bind finiteSum.sym [f.val]
      (evalArgumentsWithPowers I P ρ (.cons (.int 0) (.cons e.polynomialDegree .nil))) = _
    rw [a, s.2, Polynomial.eval_eq_sum_range]

/-! ### Rules -/

section Rules

variable {r : CalculusRule}

/-- The rule `r` is `∫ C p dx = ∫ C Σₖ Coeff(p, k) x^k dx`, with conditions that make `p` a
polynomial in `x` other than 0. -/
structure IsCoefficientExpansion (r : CalculusRule) : Prop where
  shape : r.shape = .antiderivRec := by rfl
  x : r.x = "x" := by rfl
  result : r.result = .var "I1" := by rfl
  integrals : r.integrals = [("I1", newIntegrand r)] := by rfl
  expansion : (newIntegrand r).expandedFactor =
    (newIntegrand r).expandedFactor.summedPolynomial.coefficientSum := by rfl
  factors : @List.isPerm _ instBEqOfDecidableEq r.body.factors ((newIntegrand r).cofactors.flatMap Expr.factors ++
    (newIntegrand r).expandedFactor.summedPolynomial.factors) = true := by decide
  polynomial : (newIntegrand r).expandedFactor.summedPolynomial.isPolynomial r.conditions = true :=
    by decide
  nonzero : ((newIntegrand r).expandedFactor.summedPolynomial.isProductOfPowers ||
    r.conditions.any fun c => decide
      (c = .defined (newIntegrand r).expandedFactor.summedPolynomial.polynomialDegree)) = true := by
    decide
  excluded : r.excluded = [] := by rfl
  offCutReal : r.offCutReal = [] := by rfl
  offCutComplex : r.offCutComplex = [] := by rfl

/-- The rule `r` is `∫ e d⁻¹ dx = ∫ (q + r d⁻¹) dx` with the quotient `q` and the remainder `r` of
`e` by `d`, with conditions that make `e` and `d` polynomials in `x`. -/
structure IsPolynomialDivision (r : CalculusRule) : Prop where
  shape : r.shape = .antiderivRec := by rfl
  x : r.x = "x" := by rfl
  body : r.body = .app2 .mul r.body.quotientParts.1 (.pow r.body.quotientParts.2 (.int (-1))) := by
    rfl
  result : r.result = .var "I1" := by rfl
  integrals : r.integrals = [("I1",
    .quotientAndRemainder r.body.quotientParts.1 r.body.quotientParts.2)] := by rfl
  polynomials : (r.body.quotientParts.1.isPolynomial r.conditions &&
    r.body.quotientParts.2.isPolynomial r.conditions) = true := by decide
  excluded : r.excluded = [] := by rfl
  offCutReal : r.offCutReal = [] := by rfl
  offCutComplex : r.offCutComplex = [] := by rfl

/-- No condition says that a function `f(x)` is a polynomial. -/
def withoutPolynomialFunctions (cs : List Condition) : Bool :=
  cs.all fun c => match c with
    | .pred _ _ _ _ => false
    | _ => true

theorem not_exists_polynomial_condition {cs : List Condition}
    (h : withoutPolynomialFunctions cs = true) : ¬ ∃ f, polynomialCondition f ∈ cs :=
  fun ⟨f, hf⟩ => Bool.false_ne_true (List.all_eq_true.1 h _ hf)

theorem holdsAwayFromExcludedPointsWithPowers_of_coefficient_expansion [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : (∃ f, polynomialCondition f ∈ r.conditions) → I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning finiteSum.sym finiteSumMeaning) (hr : IsCoefficientExpansion r) :
    r.HoldsAwayFromExcludedPointsWithPowers I P := by
  have h : ReductionHoldsForAllExponents I P "x" r.conditions r.body (.var "I1") [("I1", newIntegrand r)] := by
    refine reductionHoldsForAllExponents_expand_factor (by decide)
      (e := (newIntegrand r).expandedFactor.summedPolynomial)
      ((@List.isPerm_iff _ instBEqOfDecidableEq _ _ _).1 hr.factors) fun env hc t hd => ?_
    obtain ⟨p, hp⟩ := exists_reads_as L hP hc hr.polynomial
    have hρ : ∀ y, y ≠ "x" → y ≠ "k" → Function.update env "x" t y = env y :=
      fun y hy _ => Function.update_of_ne hy _ _
    have hv : evalWithPowers I P (Function.update env "x" t)
        (newIntegrand r).expandedFactor.summedPolynomial =
          p.eval (Function.update env "x" t "x") :=
      (evalWithPowers_eq_eval I P L.pow.pow_int _ _ (hp _ hρ).1).trans (hp _ hρ).2
    have h0 : p ≠ 0 := by
      rcases (Bool.or_eq_true _ _).mp hr.nonzero with h₁ | h₁
      · rintro rfl
        refine ne_zero_of_is_product_of_powers L (fun m hm hx => ?_) hr.polynomial h₁ hd
          (hv.trans Polynomial.eval_zero)
        obtain ⟨N, hN⟩ := exists_nat_of_natural_exponent L hc hm
        exact ⟨N, (Function.update_of_ne hx _ _).trans hN⟩
      · have h₂ : polynomialOfFunction (bodyFunction I env
            (newIntegrand r).expandedFactor.summedPolynomial).val ≠ 0 :=
          ((hX.2 [bodyFunction I env _] []).1 (hc _ (mem_of_any h₁)).2.2).2
        rwa [polynomialOfFunction_eq fun v => (body_function_read (ρ := env) hp (fun _ _ _ => rfl) v).2] at h₂
    obtain ⟨h₁, h₂⟩ := coefficient_sum_read (P := P) hC hX hS hp hρ h0
    rw [← hr.expansion] at h₁ h₂
    exact ⟨h₁, h₂.trans hv.symm⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.excluded, CalculusRule.HoldsForIntegrandWithPowers, hr.shape, hr.x, hr.result]
  rw [hr.integrals]
  exact h

theorem holdsAwayFromExcludedPointsWithPowers_of_polynomial_division [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : (∃ f, polynomialCondition f ∈ r.conditions) → I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning polynomialQuotient.sym polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning polynomialRemainder.sym polynomialRemainderMeaning) (hr : IsPolynomialDivision r) :
    r.HoldsAwayFromExcludedPointsWithPowers I P := by
  obtain ⟨he, hd⟩ := (Bool.and_eq_true _ _).mp hr.polynomials
  have h : ReductionHoldsForAllExponents I P "x" r.conditions
      (.app2 .mul r.body.quotientParts.1 (.pow r.body.quotientParts.2 (.int (-1)))) (.var "I1")
      [("I1", .quotientAndRemainder r.body.quotientParts.1 r.body.quotientParts.2)] := by
    refine reductionHoldsForAllExponents_expand_factor (by decide)
      (e := .app2 .mul r.body.quotientParts.1 (.pow r.body.quotientParts.2 (.int (-1))))
      (List.Perm.refl _) fun env hc t hD => ?_
    obtain ⟨p, hp⟩ := exists_reads_as L hP hc he
    obtain ⟨q, hq⟩ := exists_reads_as L hP hc hd
    have hρ : ∀ y, y ≠ "x" → y ≠ "k" → Function.update env "x" t y = env y :=
      fun y hy _ => Function.update_of_ne hy _ _
    have hx : Function.update env "x" t "x" = t := Function.update_self _ _ _
    have e₁ := (evalWithPowers_eq_eval I P L.pow.pow_int _ _ (hp _ hρ).1).trans (hp _ hρ).2
    have e₂ := (evalWithPowers_eq_eval I P L.pow.pow_int _ _ (hq _ hρ).1).trans (hq _ hρ).2
    rw [hx] at e₁ e₂
    have hD₂ : evalWithPowers I P (Function.update env "x" t) r.body.quotientParts.2 ≠ 0 := by
      rcases hD.2.2.2 with ⟨-, n, hn, h₃⟩ | h₃
      · have hn' : some (-1 : ℤ) = some n := (I.toInt?_cast (-1)).symm.trans hn
        have hn₁ := Option.some.inj hn'
        exact h₃ (by omega)
      · exact L.pow.ne_zero _ _ h₃
    have f₁ := body_function_read hp hρ
    have f₂ := body_function_read hq hρ
    obtain ⟨d₁, d₂, d₃⟩ := polynomial_division_identity hQ hR
      (f := bodyFunction I (Function.update env "x" t) r.body.quotientParts.1)
      (g := bodyFunction I (Function.update env "x" t) r.body.quotientParts.2)
      ⟨p, f₁⟩ ⟨q, f₂⟩ ⟨t, by rw [(f₂ t).2, ← e₂]; exact hD₂⟩ t
    rw [(f₁ t).2, (f₂ t).2, ← e₁, ← e₂] at d₃
    have i₁ : ∀ s : Expr, evalWithPowers I P (Function.update env "x" t) (.pow s (.int (-1))) =
        (evalWithPowers I P (Function.update env "x" t) s)⁻¹ := fun s => by
      change P.pow _ (((-1 : ℤ)) : 𝕜) = _
      rw [L.pow.pow_int, zpow_neg_one]
    have a₁ : evalArgumentsWithPowers I P (Function.update env "x" t) (.cons (.var "x") .nil) = [t] := by
      change [Function.update env "x" t "x"] = _
      rw [hx]
    refine ⟨⟨⟨⟨trivial, trivial⟩, ⟨⟨t, (f₁ t).1⟩, ⟨t, (f₂ t).1⟩, trivial⟩, ?_⟩,
      ⟨⟨trivial, trivial⟩, ⟨⟨t, (f₁ t).1⟩, ⟨t, (f₂ t).1⟩, trivial⟩, ?_⟩, hD.2⟩, ?_⟩
    · rw [a₁]; exact d₁
    · rw [a₁]; exact d₂
    · change I.ext.bind polynomialQuotient.sym
          [(bodyFunction I (Function.update env "x" t) r.body.quotientParts.1).val,
            (bodyFunction I (Function.update env "x" t) r.body.quotientParts.2).val]
          (evalArgumentsWithPowers I P (Function.update env "x" t) (.cons (.var "x") .nil)) +
        I.ext.bind polynomialRemainder.sym
          [(bodyFunction I (Function.update env "x" t) r.body.quotientParts.1).val,
            (bodyFunction I (Function.update env "x" t) r.body.quotientParts.2).val]
          (evalArgumentsWithPowers I P (Function.update env "x" t) (.cons (.var "x") .nil)) *
        evalWithPowers I P (Function.update env "x" t) (.pow r.body.quotientParts.2 (.int (-1))) =
        evalWithPowers I P (Function.update env "x" t) r.body.quotientParts.1 *
        evalWithPowers I P (Function.update env "x" t) (.pow r.body.quotientParts.2 (.int (-1)))
      rw [a₁, i₁, d₃, add_mul, mul_assoc, mul_inv_cancel₀ hD₂, mul_one]
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.excluded, CalculusRule.HoldsForIntegrandWithPowers, hr.shape, hr.x, hr.result]
  rw [hr.integrals, hr.body]
  exact h

/-- **A rule that multiplies out a polynomial factor holds over ℝ.** -/
theorem holdsForAllExponentsWithHeads_real_of_coefficient_expansion (hr : IsCoefficientExpansion r)
    (h : withoutPolynomialFunctions r.conditions = true) :
    r.HoldsForAllExponentsWithHeads [polynomialCoefficient, polynomialDegree, finiteSum] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, polynomialCoefficient, polynomialDegree, finiteSum], fun E hE => ?_⟩
  rw [hr.offCutReal]
  exact holdsAwayFromExcludedPointsWithPowers_of_coefficient_expansion (PolynomialLawsNearPoint.realWithHeads E)
    (fun hf => (not_exists_polynomial_condition h hf).elim) (hE polynomialCoefficient (by simp) _ rfl)
    (hE polynomialDegree (by simp) _ rfl) (hE finiteSum (by simp) _ rfl) hr

/-- **A rule that multiplies out a polynomial factor holds over ℂ.** -/
theorem holdsForAllExponentsWithHeads_complex_of_coefficient_expansion (hr : IsCoefficientExpansion r)
    (h : withoutPolynomialFunctions r.conditions = true) :
    r.HoldsForAllExponentsWithHeads [polynomialCoefficient, polynomialDegree, finiteSum] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, polynomialCoefficient, polynomialDegree, finiteSum], fun E hE => ?_⟩
  rw [hr.offCutComplex]
  exact holdsAwayFromExcludedPointsWithPowers_of_coefficient_expansion (PolynomialLawsNearPoint.complexWithHeads E)
    (fun hf => (not_exists_polynomial_condition h hf).elim) (hE polynomialCoefficient (by simp) _ rfl)
    (hE polynomialDegree (by simp) _ rfl) (hE finiteSum (by simp) _ rfl) hr

/-- **The same over ℝ for a factor with a function `f(x)`** that a condition makes a polynomial. -/
theorem holdsForAllExponentsWithHeads_real_of_polynomial_function_expansion (hr : IsCoefficientExpansion r) :
    r.HoldsForAllExponentsWithHeads [isPolynomial, polynomialCoefficient, polynomialDegree, finiteSum] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, isPolynomial, polynomialCoefficient, polynomialDegree, finiteSum], fun E hE => ?_⟩
  rw [hr.offCutReal]
  exact holdsAwayFromExcludedPointsWithPowers_of_coefficient_expansion (PolynomialLawsNearPoint.realWithHeads E)
    (fun _ => hE isPolynomial (by simp) _ rfl) (hE polynomialCoefficient (by simp) _ rfl)
    (hE polynomialDegree (by simp) _ rfl) (hE finiteSum (by simp) _ rfl) hr

/-- **The same over ℂ for a factor with a function `f(x)`** that a condition makes a polynomial. -/
theorem holdsForAllExponentsWithHeads_complex_of_polynomial_function_expansion (hr : IsCoefficientExpansion r) :
    r.HoldsForAllExponentsWithHeads [isPolynomial, polynomialCoefficient, polynomialDegree, finiteSum] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, isPolynomial, polynomialCoefficient, polynomialDegree, finiteSum], fun E hE => ?_⟩
  rw [hr.offCutComplex]
  exact holdsAwayFromExcludedPointsWithPowers_of_coefficient_expansion (PolynomialLawsNearPoint.complexWithHeads E)
    (fun _ => hE isPolynomial (by simp) _ rfl) (hE polynomialCoefficient (by simp) _ rfl)
    (hE polynomialDegree (by simp) _ rfl) (hE finiteSum (by simp) _ rfl) hr

/-- **A rule that divides one polynomial by another holds over ℝ.** -/
theorem holdsForAllExponentsWithHeads_real_of_polynomial_division (hr : IsPolynomialDivision r)
    (h : withoutPolynomialFunctions r.conditions = true) :
    r.HoldsForAllExponentsWithHeads [polynomialQuotient, polynomialRemainder] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, polynomialQuotient, polynomialRemainder], fun E hE => ?_⟩
  rw [hr.offCutReal]
  exact holdsAwayFromExcludedPointsWithPowers_of_polynomial_division (PolynomialLawsNearPoint.realWithHeads E)
    (fun hf => (not_exists_polynomial_condition h hf).elim)
    (hE polynomialQuotient (by simp) _ rfl) (hE polynomialRemainder (by simp) _ rfl) hr

/-- **A rule that divides one polynomial by another holds over ℂ.** -/
theorem holdsForAllExponentsWithHeads_complex_of_polynomial_division (hr : IsPolynomialDivision r)
    (h : withoutPolynomialFunctions r.conditions = true) :
    r.HoldsForAllExponentsWithHeads [polynomialQuotient, polynomialRemainder] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, polynomialQuotient, polynomialRemainder], fun E hE => ?_⟩
  rw [hr.offCutComplex]
  exact holdsAwayFromExcludedPointsWithPowers_of_polynomial_division (PolynomialLawsNearPoint.complexWithHeads E)
    (fun hf => (not_exists_polynomial_condition h hf).elim)
    (hE polynomialQuotient (by simp) _ rfl) (hE polynomialRemainder (by simp) _ rfl) hr

end Rules

end OSR.Toolkit
