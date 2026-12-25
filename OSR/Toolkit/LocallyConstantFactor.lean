module

public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.String
public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Toolkit.LogarithmicDerivative

@[expose] public section

/-!
# Locally constant factors: rules `∫ F = C(x) ∫ H`

Many of Rubi's rules only move a power: `(e x) ^ m` becomes `x ^ m`, and
`(a + b x) ^ m (c + d x) ^ m` becomes `(a c + b d x²) ^ m`.  The factor `C` in front of the new
integral is then a quotient of powers with derivative zero, and the other factors of the integrand
stay as they are.  `InterpretationLaws.reductionHolds_of_locally_constant_factor` proves such a rule from a statement about the powers that
change; the other factors only have to be the same, in any order.

* `InterpretationLaws.reductionHolds_scaled_monomial_with_integer_part`, `InterpretationLaws.reductionHolds_mul_const_pow_div_pow`: `C = e ^ k (e x) ^ (m - k) / x ^ (m - k)` and
  `C = (e x) ^ m / x ^ m`, over ℝ and ℂ;
* `MonomialLaws.reductionHolds_conjugate_factor`: `C = u ^ q w ^ q / z ^ q` with `z = u w`, over ℝ.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The factors of a product. -/
def factorsOfProduct : Expr → List Expr
  | .app2 .mul a b => factorsOfProduct a ++ factorsOfProduct b
  | e => [e]

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem exprValue_eq_prod_factorsOfProduct (ρ : String → 𝕜) (e : Expr) :
    exprValue I P ρ e = ((factorsOfProduct e).map (exprValue I P ρ)).prod := by
  fun_induction factorsOfProduct e with
  | case1 a b iha ihb => rw [List.map_append, List.prod_append, ← iha, ← ihb]; rfl
  | case2 e _ => simp

theorem termIsDefined_factors (ρ : String → 𝕜) (e : Expr) :
    TermIsDefined I P ρ e ↔ ∀ a ∈ factorsOfProduct e, TermIsDefined I P ρ a := by
  fun_induction factorsOfProduct e with
  | case1 a b iha ihb =>
    simp only [List.mem_append, or_imp, forall_and, ← iha, ← ihb]
    rfl
  | case2 e _ => simp

/-- An expression that occurs in a defined expression is defined. -/
theorem InterpretationLaws.termIsDefined_of_occurs (L : InterpretationLaws I P) {ρ : String → 𝕜} (s : Expr) {e : Expr}
    (h : TermIsDefined I P ρ e) (hs : (!s.isArgList && s.occurs e) = true) : TermIsDefined I P ρ s := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
  exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ((definedWithPowers_of_occurs hs.1 e hs.2).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h))

/-- The factors `Es` without one `a`. -/
def factorsWithoutExpression (a : Expr) (Es : List Expr) : List Expr := @List.erase _ instBEqOfDecidableEq Es a

/-- `a` is one of the factors `Es`. -/
def expressionIsMember (a : Expr) (Es : List Expr) : Bool := Es.any fun b => decide (b = a)

theorem mem_of_expressionIsMember {a : Expr} {Es : List Expr} (h : expressionIsMember a Es = true) : a ∈ Es := by
  simpa [expressionIsMember] using h

theorem perm_cons_factorsWithoutExpression {a : Expr} {Es : List Expr} (h : a ∈ Es) : Es.Perm (a :: factorsWithoutExpression a Es) :=
  @List.perm_cons_erase _ instBEqOfDecidableEq _ _ _ h

/-- `e` with the expression `t` in place of the variable `n`, outside binders. -/
def putVar (n : String) (t : Expr) : Expr → Expr
  | .var m => if m = n then t else .var m
  | .app1 o a => .app1 o (putVar n t a)
  | .app2 o a b => .app2 o (putVar n t a) (putVar n t b)
  | .pow a b => .pow (putVar n t a) (putVar n t b)
  | .head s a => .head s (putVar n t a)
  | .fn s a => .fn s (putVar n t a)
  | .cons a b => .cons (putVar n t a) (putVar n t b)
  | e => e

theorem closed_putVar {n : String} {t : Expr} (e : Expr) (h : e.closed = true) :
    (putVar n t e).closed = true := by
  induction e <;> simp_all [putVar]

theorem equalValues_putVar {ρ : String → 𝕜} {n : String} {t : Expr} (hd : DefinedWithPowers I P ρ t)
    (ht : evalWithPowers I P ρ t = ρ n) (e : Expr) :
    EqualValues I P ρ ρ e (putVar n t e) ∧ EqualArgumentValues I P ρ ρ e (putVar n t e) := by
  induction e with
  | var m =>
    refine ⟨fun _ => ?_, fun h => h.elim⟩
    by_cases hm : m = n
    · subst hm
      simpa [putVar, evalWithPowers] using ⟨hd, ht⟩
    · simp [putVar, hm, DefinedWithPowers]
  | app1 o a ih => exact ⟨.app1 o ih.1, fun h => h.elim⟩
  | app2 o a b iha ihb => exact ⟨.app2 o iha.1 ihb.1, fun h => h.elim⟩
  | pow a b iha ihb => exact ⟨.pow iha.1 ihb.1 (closed_putVar b), fun h => h.elim⟩
  | head s a ih => exact ⟨.head s ih.2, fun h => h.elim⟩
  | fn s a ih => exact ⟨.fn s ih.2, fun h => h.elim⟩
  | cons a b iha ihb => exact ⟨fun h => h.elim, .cons iha.1 ihb.2⟩
  | _ => exact ⟨fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩

/-- Several variables are replaced, one after the other. -/
def putVars (ts : List (String × Expr)) (e : Expr) : Expr :=
  ts.foldl (fun e t => putVar t.1 t.2 e) e

/-- `c` is one of the conditions. -/
def hasCondition (cs : List Condition) (c : Condition) : Bool := cs.any fun d => decide (d = c)

/-- The conditions give the variables of `ts` as expressions without `x`. -/
def allSubstitutionsAreConditions (cs : List Condition) (ts : List (String × Expr)) : Bool :=
  ts.all fun t => t.1 ≠ "x" && containsNoIntegral ["x"] t.2 &&
    hasCondition cs (.eq (.var t.1) t.2)

/-- Two lists have the same entries, in any order. -/
def samePerm (As Bs : List Expr) : Bool := @List.isPerm _ instBEqOfDecidableEq As Bs

theorem perm_of_samePerm {As Bs : List Expr} (h : samePerm As Bs = true) : As.Perm Bs :=
  (@List.isPerm_iff _ instBEqOfDecidableEq _ _ _).1 h

theorem AllConditionsHold.conditionHolds_of_mem {ρ : String → 𝕜} {cs : List Condition} (h : AllConditionsHold I P ρ cs) (i : ℕ) {c : Condition}
    (hc : cs[i]? = some c) : ConditionHolds I P ρ c := by
  induction cs generalizing i with
  | nil => simp at hc
  | cons d cs ih => cases i with
    | zero => exact Option.some.inj hc ▸ h.1
    | succ i => exact ih h.2 i hc

theorem AllConditionsHold.conditionHolds_of_contains_condition {ρ : String → 𝕜} {cs : List Condition} (h : AllConditionsHold I P ρ cs) {c : Condition}
    (hc : hasCondition cs c = true) : ConditionHolds I P ρ c := by
  obtain ⟨d, hd, rfl⟩ : ∃ d ∈ cs, d = c := by simpa [hasCondition] using hc
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hd
  exact h.conditionHolds_of_mem i hi

/-- With the variables of `ts` replaced, an expression has the same value. -/
theorem InterpretationLaws.equalValues_putVars (L : InterpretationLaws I P) {env : String → 𝕜} {cs : List Condition}
    (hc : AllConditionsHold I P env cs) (x : 𝕜) {ts : List (String × Expr)} (hs : allSubstitutionsAreConditions cs ts = true)
    (e : Expr) : EqualValues I P (Function.update env "x" x) (Function.update env "x" x) e
      (putVars ts e) := by
  induction ts generalizing e with
  | nil => exact fun h => ⟨h, rfl⟩
  | cons t ts ih =>
    simp only [allSubstitutionsAreConditions, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
    refine EqualValues.trans (equalValues_putVar ?_ ?_ e).1 (ih (by simpa [allSubstitutionsAreConditions] using h4) _)
    all_goals
      obtain ⟨-, d, h⟩ := hc.conditionHolds_of_contains_condition h3
      have := L.exprValue_congr_assignment (ρ := Function.update env "x" x) (ρ' := env) t.2 fun m hm =>
        Function.update_of_ne (by
          have := List.all_eq_true.1 h2 m hm
          simpa using this) _ _
    · exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (this.2.2 d)
    · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, this.1, ← h, Function.update_of_ne h1]
      rfl

end

section

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

variable (I P) in
/-- Where the expressions `As` are defined, so are the expressions `Bs`, with the same values. -/
def SameFactors (ρ : String → 𝕜) : List Expr → List Expr → Prop
  | a :: As, b :: Bs => (TermIsDefined I P ρ a → TermIsDefined I P ρ b ∧ exprValue I P ρ b = exprValue I P ρ a) ∧ SameFactors ρ As Bs
  | [], [] => True
  | _, _ => False

theorem InterpretationLaws.have_same_values_map_substitute_variables (L : InterpretationLaws I P) {env : String → 𝕜} {cs : List Condition}
    (hc : AllConditionsHold I P env cs) (x : 𝕜) {ts : List (String × Expr)} (hs : allSubstitutionsAreConditions cs ts = true)
    (As : List Expr) : SameFactors I P (Function.update env "x" x) As (As.map (putVars ts)) := by
  induction As with
  | nil => trivial
  | cons a As ih =>
    refine ⟨fun h => ?_, ih⟩
    obtain ⟨h1, h2⟩ := L.equalValues_putVars hc x hs a ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h)
    exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1, by rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, h2]⟩

theorem SameFactors.defined_and_prod_eq {ρ : String → 𝕜} {As Bs : List Expr} (h : SameFactors I P ρ As Bs)
    (hA : ∀ a ∈ As, TermIsDefined I P ρ a) :
    (∀ b ∈ Bs, TermIsDefined I P ρ b) ∧ (Bs.map (exprValue I P ρ)).prod = (As.map (exprValue I P ρ)).prod := by
  induction As generalizing Bs with
  | nil => cases Bs with
    | nil => simp
    | cons b Bs => exact h.elim
  | cons a As ih => cases Bs with
    | nil => exact h.elim
    | cons b Bs =>
      obtain ⟨h1, h2⟩ := h.1 (hA a (by simp))
      obtain ⟨h3, h4⟩ := ih h.2 fun c hc => hA c (by simp [hc])
      exact ⟨by simpa using ⟨h1, h3⟩, by simp [h2, h4]⟩

/-- **A locally constant factor.**  The factors of `F` are `Fs` and `As`, those of `H` are `Hs` and
`Bs`, where `As` and `Bs` have the same values; `C` has the derivative zero, and `C Hs = Fs`. -/
theorem InterpretationLaws.reductionHolds_of_locally_constant_factor (L : InterpretationLaws I P) {cs : List Condition} {F C H : Expr} {n : String}
    (Fs Hs As Bs : List Expr) (hF : (factorsOfProduct F).Perm (Fs ++ As))
    (hH : (factorsOfProduct H).Perm (Hs ++ Bs)) (hn : n ≠ "x" ∧ containsNoIntegral [n] C = true)
    (hAB : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      SameFactors I P (Function.update env "x" x) As Bs)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F) →
        (∀ a ∈ Hs, TermIsDefined I P (Function.update env "x" x) a) ∧
          TermIsDefined I P (Function.update env "x" x) C ∧
          HasDerivAt (fun v => exprValue I P (Function.update env "x" v) C) 0 x ∧
          exprValue I P (Function.update env "x" x) C *
              (Hs.map (exprValue I P (Function.update env "x" x))).prod =
            (Fs.map (exprValue I P (Function.update env "x" x))).prod) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] := by
  refine L.reduction_holds_of_factor_derivative_zero hn fun env hc x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h env hc x hx
  have h5 := (termIsDefined_factors _ _).1 hx.self_of_nhds
  obtain ⟨h6, h7⟩ := (hAB env hc x).defined_and_prod_eq fun a ha =>
    h5 a (hF.mem_iff.2 (List.mem_append_right _ ha))
  refine ⟨⟨(termIsDefined_factors _ _).2 fun a ha => ?_, trivial⟩, h2, h3, ?_⟩
  · rcases List.mem_append.1 (hH.mem_iff.1 ha) with ha | ha
    · exact h1 a ha
    · exact h6 a ha
  · rw [exprValue_eq_prod_factorsOfProduct _ H, exprValue_eq_prod_factorsOfProduct _ F, (hH.map _).prod_eq, (hF.map _).prod_eq,
      List.map_append, List.map_append, List.prod_append, List.prod_append, ← mul_assoc, h4, h7]

/-! ### `(e x) ^ m` -/

/-- `e ^ k (e x) ^ (m - k) / x ^ (m - k)` for an integer `k`: it is defined, its derivative is `0`,
and times `x ^ m` it is `(e x) ^ m`. -/
theorem InterpretationLaws.hasDerivAt_scaled_monomial_ratio_eq_zero (L : InterpretationLaws I P) {e x m k : 𝕜} (he : e ≠ 0) (j : ℤ) (hk : k = j)
    (h1 : P.powDefined (e * x) m) (h2 : P.powDefined x m) :
    P.powDefined (e * x) (m + -1 * k) ∧ P.powDefined x (m + -1 * k) ∧
      P.pow x (m + -1 * k) ≠ 0 ∧
      HasDerivAt (fun v => P.pow e k * P.pow (e * v) (m + -1 * k) * (P.pow v (m + -1 * k))⁻¹) 0 x ∧
      P.pow e k * P.pow (e * x) (m + -1 * k) * (P.pow x (m + -1 * k))⁻¹ * P.pow x m =
        P.pow (e * x) m := by
  have hx := L.pow.ne_zero _ _ h2
  have hq : m + -1 * k = m + (-j : ℤ) := by rw [hk]; push_cast; ring
  rw [hq]
  have g1 := L.pow.shift_defined _ _ (-j) h1
  have g2 := L.pow.shift_defined _ _ (-j) h2
  have p1 := L.alg.ne_zero _ _ g1
  have p2 := L.alg.ne_zero _ _ g2
  refine ⟨g1, g2, p2, ?_, ?_⟩
  · have X := HasLogarithmicDerivativeAsLeftFactorAt.id hx
    have E := HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt (f := fun v => e * v) (t := x) (mul_ne_zero he hx)
      ((hasDerivAt_id x).const_mul e)
    have H := (((E.pow L.pow g1 p1).mul (X.pow L.pow g2 p2).inv).deriv.const_mul (P.pow e k))
    refine (H.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
    · simp only [mul_assoc]
    · field_simp
      ring
  · rw [hk, L.pow.pow_int, L.pow.pow_add_int _ _ _ (mul_ne_zero he hx),
      L.pow.pow_add_int _ _ _ hx, mul_zpow]
    have p3 := L.alg.ne_zero _ _ h2
    have z1 := zpow_ne_zero j he
    have z2 := zpow_ne_zero j hx
    simp only [zpow_neg]
    field_simp

/-- `x ^ m` is defined where `x ^ n` is, if `(m + 1) / n` is an integer. -/
theorem InterpretationLaws.powDefined_of_exponent_ratio_int (L : InterpretationLaws I P) {x m n : 𝕜} (j : ℤ) (hn : n ≠ 0)
    (h : P.powDefined x n) (hj : (m + 1) * n⁻¹ = j) : P.powDefined x m :=
  L.pow.defined_of_eq_add_int (-1) (L.alg.mul_int _ _ j h).1 (by rw [← hj]; push_cast; field_simp; ring)

/-- A base with one power that is not an integer power has all powers. -/
def NonintegerPowerImpliesAllPowers (P : PowerExtension I) : Prop :=
  ∀ {u q : 𝕜} (p : 𝕜), P.powDefined u q → (¬ ∃ k : ℤ, q = k) → P.powDefined u p

variable (I P) in
/-- `x ^ m` is defined wherever `F` is. -/
def MonomialDefined (cs : List Condition) (F : Expr) (m : String) : Prop :=
  ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
    TermIsDefined I P (Function.update env "x" x) F → P.powDefined x (env m)

theorem InterpretationLaws.powDefined_x_of_pow_occurs (L : InterpretationLaws I P) {env : String → 𝕜} {x : 𝕜} {F : Expr} {n : String}
    (hn : n ≠ "x") (h : TermIsDefined I P (Function.update env "x" x) F)
    (ho : Expr.occurs (.pow (.var "x") (.var n)) F = true) : P.powDefined x (env n) := by
  have := L.termIsDefined_of_occurs (.pow (.var "x") (.var n)) h (by simpa [Expr.isArgList] using ho)
  simpa [TermIsDefined, exprValue, hn, Expr.closed] using this

/-- `x ^ n` occurs in the integrand `F`, and the conditions `ds` are given. -/
def hasPower (cs : List Condition) (F : Expr) (n : String) (ds : List Condition) : Bool :=
  decide (n ≠ "x") && Expr.occurs (.pow (.var "x") (.var n)) F && ds.all (hasCondition cs)

/-- `x ^ n` occurs in the integrand, and `(m + 1) / n` is an integer. -/
theorem MonomialDefined.of_succ_div_int (L : InterpretationLaws I P) {cs : List Condition} {F : Expr} {m : String}
    (n : String)
    (hs : hasPower cs F n [.ne (.var n) (.int 0),
      .int (.app2 .mul (.app2 .add (.var m) (.int 1)) (.pow (.var n) (.int (-1))))] = true) :
    MonomialDefined I P cs F m := by
  simp only [hasPower, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hs
  obtain ⟨⟨hx, ho⟩, h0, h1⟩ := hs
  intro env hc x hF
  have h0 := (hc.conditionHolds_of_contains_condition h0).2.2
  obtain ⟨-, j, hj⟩ := hc.conditionHolds_of_contains_condition h1
  simp only [exprValue, Int.cast_zero, Int.cast_one, zpow_neg_one] at h0 hj
  exact L.powDefined_of_exponent_ratio_int j h0 (L.powDefined_x_of_pow_occurs hx hF ho) hj

/-- `x ^ n` occurs in the integrand, and `n` is not an integer. -/
theorem MonomialDefined.of_nint (L : InterpretationLaws I P) (A : NonintegerPowerImpliesAllPowers P) {cs : List Condition} {F : Expr}
    {m : String} (n : String)
    (hs : hasPower cs F n [.nint (.var n)] = true) :
    MonomialDefined I P cs F m := by
  simp only [hasPower, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hs
  obtain ⟨⟨hx, ho⟩, h0⟩ := hs
  intro env hc x hF
  have h0 := (hc.conditionHolds_of_contains_condition h0).2
  exact A _ (L.powDefined_x_of_pow_occurs hx hF ho) (by simpa [exprValue] using h0)

/-- `x ^ n` occurs in the integrand, and `m + 1` is an integer multiple of `n`. -/
theorem MonomialDefined.of_multiple (L : InterpretationLaws I P) {cs : List Condition} {F : Expr} {m : String}
    (n : String)
    (hs : hasPower cs F n [] = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∃ j : ℤ, env m + 1 = env n * j) :
    MonomialDefined I P cs F m := by
  simp only [hasPower, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨hx, ho⟩ := hs
  intro env hc x hF
  obtain ⟨j, hj⟩ := h env hc
  exact L.pow.defined_of_eq_add_int (-1) (L.alg.mul_int _ _ j (L.powDefined_x_of_pow_occurs hx hF ho)).1
    (by rw [← hj]; push_cast; ring)

/-- `x ^ n` occurs in the integrand, and `(m + 1) / (2 n)` is an integer. -/
theorem MonomialDefined.of_succ_div_two_mul_int (L : InterpretationLaws I P) {cs : List Condition} {F : Expr} {m : String}
    (n : String)
    (hs : hasPower cs F n [.ne (.var n) (.int 0),
      .int (.app2 .mul (.app2 .add (.var m) (.int 1))
        (.pow (.app2 .mul (.int 2) (.var n)) (.int (-1))))] = true) :
    MonomialDefined I P cs F m := .of_multiple L n
    (by simp_all [hasPower]) fun env hc => by
  simp only [hasPower, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hs
  obtain ⟨⟨hx, ho⟩, h0, h1⟩ := hs
  have h0 := (hc.conditionHolds_of_contains_condition h0).2.2
  obtain ⟨-, j, hj⟩ := hc.conditionHolds_of_contains_condition h1
  simp only [exprValue, Int.cast_zero, Int.cast_one, zpow_neg_one, Int.cast_ofNat] at h0 hj
  exact ⟨2 * j, by push_cast; rw [← hj]; field_simp⟩

/-- `x ^ n` occurs in the integrand, and `2 n` is not an integer. -/
theorem MonomialDefined.of_nint_two (L : InterpretationLaws I P) (A : NonintegerPowerImpliesAllPowers P) {cs : List Condition} {F : Expr}
    {m : String} (n : String)
    (hs : hasPower cs F n [.nint (.app2 .mul (.int 2) (.var n))] = true) :
    MonomialDefined I P cs F m := by
  simp only [hasPower, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hs
  obtain ⟨⟨hx, ho⟩, h0⟩ := hs
  intro env hc x hF
  have h0 := (hc.conditionHolds_of_contains_condition h0).2
  refine A _ (L.powDefined_x_of_pow_occurs hx hF ho) ?_
  rintro ⟨k, hk⟩
  exact h0 ⟨2 * k, by simp [exprValue, hk]⟩

/-- What `InterpretationLaws.reductionHolds_scaled_monomial_with_integer_part` and `InterpretationLaws.reductionHolds_mul_const_pow_div_pow` ask of the terms of a rule. -/
def monomialCheck (cs : List Condition) (F H : Expr) (e m : String) (ts : List (String × Expr)) : Bool :=
  let a : Expr := .pow (.app2 .mul (.var e) (.var "x")) (.var m)
  allSubstitutionsAreConditions cs ts && expressionIsMember a (factorsOfProduct F) &&
    samePerm (factorsOfProduct H) (.pow (.var "x") (.var m) :: (factorsWithoutExpression a (factorsOfProduct F)).map (putVars ts)) &&
    decide (e ≠ "x" ∧ m ≠ "x" ∧ e ≠ "I1" ∧ m ≠ "I1") && hasCondition cs (.ne (.var e) (.int 0))

/-- **The factor `e ^ k (e x) ^ (m - k) / x ^ (m - k)`**, for an integer `k = k(m)`.  In the new
integrand the variables of `ts` are written as expressions. -/
theorem InterpretationLaws.reductionHolds_scaled_monomial_with_integer_part (L : InterpretationLaws I P) {cs : List Condition} {F H : Expr} (e m k : String)
    (ts : List (String × Expr)) (hs : monomialCheck cs F H e m ts = true)
    (hk : hasCondition cs (.int (.fn k (.cons (.var m) .nil))) = true)
    (h : MonomialDefined I P cs F m) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .mul (.app2 .mul (.app2 .mul
      (.pow (.var e) (.fn k (.cons (.var m) .nil)))
      (.pow (.app2 .mul (.var e) (.var "x")) (.app2 .add (.var m)
        (.app2 .mul (.int (-1)) (.fn k (.cons (.var m) .nil))))))
      (.pow (.pow (.var "x") (.app2 .add (.var m)
        (.app2 .mul (.int (-1)) (.fn k (.cons (.var m) .nil))))) (.int (-1)))) (.var "I1"))
      [("I1", H)] := by
  simp only [monomialCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨hs, hF⟩, hH⟩, x1, x2, x3, x4⟩, he⟩ := hs
  replace hF := mem_of_expressionIsMember hF
  refine L.reductionHolds_of_locally_constant_factor [_] [_] _ _ (perm_cons_factorsWithoutExpression hF) (perm_of_samePerm hH) (by simp [containsNoIntegral, Expr.varList, x3, x4])
    (fun _ hc x => L.have_same_values_map_substitute_variables hc x hs _) fun env hc x hF' => ?_
  have hF0 := hF'.self_of_nhds
  have he := (hc.conditionHolds_of_contains_condition he).2.2
  obtain ⟨d1, j, hj⟩ := hc.conditionHolds_of_contains_condition hk
  have h2 := h env hc x hF0
  have h1 := (termIsDefined_factors _ _).1 hF0 _ hF
  simp only [TermIsDefined, exprValue, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_eq_true,
    false_and, false_or, true_and, ne_eq, x1, x2, not_false_eq_true, Function.update_of_ne,
    Function.update_self, Int.cast_zero, List.mem_singleton, forall_eq, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, Bool.and_false,
    zpow_neg_one, Int.cast_neg, Int.cast_one, and_true] at he h1 d1 hj ⊢
  obtain ⟨a1, a2, a3, a4, a5⟩ := L.hasDerivAt_scaled_monomial_ratio_eq_zero he j hj h1 h2
  refine ⟨h2, ⟨⟨⟨d1, ?_⟩, ⟨d1, a1⟩⟩, ⟨d1, a2⟩, fun _ => a3⟩, a4, a5⟩
  rw [hj]
  exact L.pow.int_defined _ _ he

/-- **The factor `(e x) ^ m / x ^ m`.** -/
theorem InterpretationLaws.reductionHolds_mul_const_pow_div_pow (L : InterpretationLaws I P) {cs : List Condition} {F H : Expr} (e m : String)
    (ts : List (String × Expr)) (hs : monomialCheck cs F H e m ts = true) (h : MonomialDefined I P cs F m) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .mul (.app2 .mul
      (.pow (.app2 .mul (.var e) (.var "x")) (.var m))
      (.pow (.pow (.var "x") (.var m)) (.int (-1)))) (.var "I1")) [("I1", H)] := by
  simp only [monomialCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨hs, hF⟩, hH⟩, x1, x2, x3, x4⟩, he⟩ := hs
  replace hF := mem_of_expressionIsMember hF
  refine L.reductionHolds_of_locally_constant_factor [_] [_] _ _ (perm_cons_factorsWithoutExpression hF) (perm_of_samePerm hH) (by simp [containsNoIntegral, Expr.varList, x3, x4])
    (fun _ hc x => L.have_same_values_map_substitute_variables hc x hs _) fun env hc x hF' => ?_
  have hF0 := hF'.self_of_nhds
  have he := (hc.conditionHolds_of_contains_condition he).2.2
  have h2 := h env hc x hF0
  have h1 := (termIsDefined_factors _ _).1 hF0 _ hF
  simp only [TermIsDefined, exprValue, Expr.closed, Bool.false_eq_true,
    false_and, false_or, true_and, ne_eq, x1, x2, not_false_eq_true, Function.update_of_ne,
    Function.update_self, Int.cast_zero, List.mem_singleton, forall_eq, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, zpow_neg_one] at he h1 ⊢
  obtain ⟨a1, a2, a3, a4, a5⟩ := L.hasDerivAt_scaled_monomial_ratio_eq_zero (k := 0) he 0 (by simp) h1 h2
  have e0 : P.pow (env e) 0 = 1 := by simpa using L.pow.pow_int (env e) 0
  simp only [mul_zero, add_zero, e0, one_mul] at a1 a2 a3 a4 a5
  exact ⟨h2, ⟨h1, h2, fun _ => a3⟩, a4, a5⟩

/-! ### `u ^ m w ^ m = (u w) ^ m` over ℝ -/

/-- `u ^ (m - k) w ^ (m - k) / z ^ (m - k)` for an integer `k`, where `z = u w`: it is `1`. -/
theorem MonomialLaws.pow_mul_pow_div_pow_eq_one_of_product (Mo : MonomialLaws I P) (L : InterpretationLaws I P) {u w z m k : 𝕜} (j : ℤ)
    (hk : k = j) (hz : z = u * w) (h1 : P.powDefined u m) (h2 : P.powDefined w m) :
    (P.powDefined z m ∧ P.pow z m = P.pow u m * P.pow w m) ∧ P.powDefined u (m + -1 * k) ∧
      P.powDefined w (m + -1 * k) ∧ P.powDefined z (m + -1 * k) ∧ P.pow z (m + -1 * k) ≠ 0 ∧
      P.pow u (m + -1 * k) * P.pow w (m + -1 * k) * (P.pow z (m + -1 * k))⁻¹ = 1 := by
  have hq : m + -1 * k = m + (-j : ℤ) := by rw [hk]; push_cast; ring
  rw [hq, hz]
  have g1 := L.pow.shift_defined _ _ (-j) h1
  have g2 := L.pow.shift_defined _ _ (-j) h2
  have a := Mo.mul ⟨h1, rfl⟩ ⟨h2, rfl⟩
  have b := Mo.mul ⟨g1, rfl⟩ ⟨g2, rfl⟩
  have c := L.alg.ne_zero _ _ b.1
  exact ⟨⟨a.1, a.2⟩, g1, g2, b.1, c, by rw [b.2] at c ⊢; exact mul_inv_cancel₀ c⟩

/-- `x ^ (2 n) = (x ^ n)²`. -/
theorem InterpretationLaws.pow_double (L : InterpretationLaws I P) {x n : 𝕜} (h : P.powDefined x n) :
    P.powDefined x (2 * n) ∧ P.pow x (2 * n) = P.pow x n ^ 2 := by
  have := L.alg.mul_int x n 2 h
  rw [Int.cast_ofNat, mul_comm] at this
  exact ⟨this.1, this.2.trans (by norm_cast)⟩

/-- `x ^ n = (x ^ l)²` for `l = n / 2`. -/
theorem InterpretationLaws.pow_of_half (L : InterpretationLaws I P) {x n l : 𝕜} (hl : l = n * 2⁻¹) (h : P.powDefined x l) :
    P.powDefined x n ∧ P.pow x n = P.pow x l ^ 2 := by
  have := L.pow_double h
  rwa [show 2 * l = n by rw [hl]; field_simp] at this

/-- What `MonomialLaws.reductionHolds_conjugate_factor` asks of the terms of a rule. -/
def conjugateCheck (cs : List Condition) (F H u w z : Expr) (m₁ m₂ m k : String)
    (ts : List (String × Expr)) : Bool :=
  let a : Expr := .pow u (.var m₁)
  let b : Expr := .pow w (.var m₂)
  allSubstitutionsAreConditions cs ts && expressionIsMember a (factorsOfProduct F) && expressionIsMember b (factorsWithoutExpression a (factorsOfProduct F)) &&
    samePerm (factorsOfProduct H)
      (.pow z (.var m) :: (factorsWithoutExpression b (factorsWithoutExpression a (factorsOfProduct F))).map (putVars ts)) &&
    decide (m₁ ≠ "x" ∧ m₂ ≠ "x" ∧ m ≠ "x" ∧ m ≠ "I1") && containsNoIntegral ["I1"] (putVars ts u) &&
    containsNoIntegral ["I1"] (putVars ts w) && containsNoIntegral ["I1"] z &&
    hasCondition cs (.int (.fn k (.cons (.var m) .nil)))

/-- The values in a condition or a base of a rule. -/
macro "read_values" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [TermIsDefined, exprValue, Expr.closed, Function.update_self, Function.update_of_ne, ne_eq,
    String.reduceEq, not_false_eq_true, Bool.false_eq_true, Bool.and_false, Bool.true_and,
    false_and, false_or, true_and, and_true, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zpow_neg_one, zpow_ofNat, Int.reduceLT, IsEmpty.forall_iff] $(l)?)

/-- **The factor `u ^ q w ^ q / z ^ q`** with `z = u w` and `q = m - k(m)`, over ℝ.  In the result
the variables of `ts` are written as expressions. -/
theorem MonomialLaws.reductionHolds_conjugate_factor (Mo : MonomialLaws I P) (L : InterpretationLaws I P) {cs : List Condition}
    {F H : Expr} (u w z : Expr) (m₁ m₂ m k : String) (ts : List (String × Expr))
    (hs : conjugateCheck cs F H u w z m₁ m₂ m k ts = true)
    (hm : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env m₁ = env m ∧ env m₂ = env m)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      TermIsDefined I P (Function.update env "x" x) u → TermIsDefined I P (Function.update env "x" x) w →
        TermIsDefined I P (Function.update env "x" x) z ∧ exprValue I P (Function.update env "x" x) z =
          exprValue I P (Function.update env "x" x) u * exprValue I P (Function.update env "x" x) w) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .mul (.app2 .mul (.app2 .mul
      (.pow (putVars ts u) (.app2 .add (.var m)
        (.app2 .mul (.int (-1)) (.fn k (.cons (.var m) .nil)))))
      (.pow (putVars ts w) (.app2 .add (.var m)
        (.app2 .mul (.int (-1)) (.fn k (.cons (.var m) .nil))))))
      (.pow (.pow z (.app2 .add (.var m)
        (.app2 .mul (.int (-1)) (.fn k (.cons (.var m) .nil))))) (.int (-1)))) (.var "I1"))
      [("I1", H)] := by
  simp only [conjugateCheck, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, hF⟩, hF'⟩, hH⟩, x1, x2, x3, x4⟩, n1⟩, n2⟩, n3⟩, hk⟩ := hs
  have hF : (factorsOfProduct F).Perm ([.pow u (.var m₁), .pow w (.var m₂)] ++
      factorsWithoutExpression (.pow w (.var m₂)) (factorsWithoutExpression (.pow u (.var m₁)) (factorsOfProduct F))) :=
    (perm_cons_factorsWithoutExpression (mem_of_expressionIsMember hF)).trans ((perm_cons_factorsWithoutExpression (mem_of_expressionIsMember hF')).cons _)
  simp only [containsNoIntegral, List.all_eq_true] at n1 n2 n3
  refine L.reductionHolds_of_locally_constant_factor _ [_] _ _ hF (perm_of_samePerm hH) ⟨by decide, ?_⟩
    (fun _ hc x => L.have_same_values_map_substitute_variables hc x hs _) fun env hc x hF' => ?_
  · simp only [containsNoIntegral, List.all_eq_true, Expr.varList, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, false_or]
    rintro a (((a1 | rfl | rfl) | (a1 | rfl | rfl)) | (a1 | rfl | rfl))
    all_goals first | exact n1 _ a1 | exact n2 _ a1 | exact n3 _ a1 | simp [x4]
  obtain ⟨d1, j, hj⟩ := hc.conditionHolds_of_contains_condition hk
  obtain ⟨e1, e2⟩ := hm env hc
  have key : ∀ v, TermIsDefined I P (Function.update env "x" v) F → _ := fun v hv => by
    have b1 := (termIsDefined_factors _ _).1 hv _ (hF.mem_iff.2 (by simp : Expr.pow u (.var m₁) ∈ _))
    have b2 := (termIsDefined_factors _ _).1 hv _ (hF.mem_iff.2 (by simp : Expr.pow w (.var m₂) ∈ _))
    simp only [TermIsDefined, exprValue, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and, ne_eq,
      x1, x2, not_false_eq_true, Function.update_of_ne, e1, e2] at b1 b2
    obtain ⟨c3, c4⟩ := h env hc v b1.1 b2.1
    have a1 := L.equalValues_putVars hc v hs u ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 b1.1)
    have a2 := L.equalValues_putVars hc v hs w ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 b2.1)
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2] at a1 a2
    exact And.intro (And.intro (And.intro a1.1 (And.intro a2.1 c3)) (And.intro a1.2 a2.2)) (Mo.pow_mul_pow_div_pow_eq_one_of_product L j hj c4 b1.2 b2.2)
  obtain ⟨⟨⟨c1, c2, c3⟩, c4, c5⟩, ⟨g1, g2⟩, g3, g4, g5, g6, g7⟩ := key x hF'.self_of_nhds
  have b1 := (termIsDefined_factors _ _).1 hF'.self_of_nhds _
    (hF.mem_iff.2 (by simp : Expr.pow u (.var m₁) ∈ _))
  simp only [TermIsDefined, exprValue, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_eq_true,
    false_and, false_or, true_and, ne_eq, x1, x2, x3, not_false_eq_true, Function.update_of_ne,
    List.mem_singleton, forall_eq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Bool.and_false, zpow_neg_one, Int.cast_neg, Int.cast_one, and_true, e1, e2]
    at d1 hj g1 g2 g3 g4 g5 g6 g7 key ⊢
  refine ⟨⟨c3, g1⟩, ⟨⟨⟨c1, d1, by rwa [c4]⟩, ⟨c2, d1, by rwa [c5]⟩⟩, ⟨c3, d1, g5⟩, fun _ => g6⟩,
    ((hasDerivAt_const x (1 : 𝕜)).congr_of_eventuallyEq (hF'.mono fun v hv => ?_)), ?_⟩
  · obtain ⟨⟨_, k4, k5⟩, _, _, _, _, _, k7⟩ := key v hv
    simpa only [k4, k5] using k7
  · rw [c4, c5, g7, one_mul, g2]

end

theorem NonintegerPowerImpliesAllPowers.real : NonintegerPowerImpliesAllPowers PowerExtension.real :=
  fun _ h hq => h.elim .inl fun h => (hq h.2).elim

theorem NonintegerPowerImpliesAllPowers.complex : NonintegerPowerImpliesAllPowers PowerExtension.complex :=
  fun _ h hq => h.elim .inl fun h => (hq h.2).elim

theorem NonintegerPowerImpliesAllPowers.realWithHeads (E : HeadInterpretation ℝ) : NonintegerPowerImpliesAllPowers (PowerExtension.realWithHeads E) :=
  fun _ h hq => h.elim .inl fun h => (hq h.2).elim

theorem NonintegerPowerImpliesAllPowers.complexWithHeads (E : HeadInterpretation ℂ) : NonintegerPowerImpliesAllPowers (PowerExtension.complexWithHeads E) :=
  fun _ h hq => h.elim .inl fun h => (hq h.2).elim

end OSR.Toolkit
