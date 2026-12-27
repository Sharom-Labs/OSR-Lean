module

public import OSR.FractionalPower.PrincipalValues.Statement

@[expose] public section

/-!
# The two domains of roots, powers, and inverse functions, compared

`HasValueOffCuts` holds wherever `DefinedWithPowers` does, and the two agree on an expression without roots and
non-integer powers of constants, and without inverse functions of constants (`Expr.hasNoConstantBases`).
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {α : Type} [Field α]

/-- A positive integer. -/
def _root_.OSR.Expr.isPositiveInteger : Expr → Bool
  | .int k => 0 < k
  | _ => false

/-- An integer, or a sum, difference, product, or negative of integers. -/
def _root_.OSR.Expr.isIntegerTerm : Expr → Bool
  | .int _ => true
  | .app1 .neg a => a.isIntegerTerm
  | .app2 .add a b | .app2 .sub a b | .app2 .mul a b => a.isIntegerTerm && b.isIntegerTerm
  | _ => false

/-- The inverse functions that have no value on their branch cuts if the argument varies.  (`ln` has one there.) -/
def _root_.OSR.UnaryOperation.isUndefinedOnCut : UnaryOperation → Bool
  | .arctan | .arctanh | .arcsin | .arccos | .arcsinh | .arccosh => true
  | _ => false

/-- Every radicand and every base of a non-integer power in the expression varies, or is a positive integer, and every
argument of an inverse function other than `ln` varies. -/
def _root_.OSR.Expr.hasNoConstantBases (varying : List String) : Expr → Bool
  | .var _ | .int _ | .const _ | .nil => true
  | .app1 o a => a.hasNoConstantBases varying && (!o.isUndefinedOnCut || a.variesWith varying)
  | .head _ a | .fn _ a | .bind _ _ _ a => a.hasNoConstantBases varying
  | .app2 .root a b => a.hasNoConstantBases varying && b.hasNoConstantBases varying &&
      (a.variesWith varying || a.isPositiveInteger)
  | .app2 _ a b | .cons a b => a.hasNoConstantBases varying && b.hasNoConstantBases varying
  | .pow a e => a.hasNoConstantBases varying && e.hasNoConstantBases varying &&
      (a.variesWith varying || a.isPositiveInteger || e.isIntegerTerm)

/-- The elements of an argument list. -/
def _root_.OSR.Expr.elements : Expr → List Expr
  | .cons a as => a :: as.elements
  | _ => []

/-- `Expr.hasNoConstantBases` for the terms of a condition. -/
def _root_.OSR.Condition.hasNoConstantBases : Condition → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b => a.hasNoConstantBases [] && b.hasNoConstantBases []
  | .int a | .nint a | .rat a | .nrat a | .defined a => a.hasNoConstantBases []
  | .pred _ x b a => b.hasNoConstantBases [x] && a.hasNoConstantBases []
  | .or c d => c.hasNoConstantBases && d.hasNoConstantBases

section Values

variable {I : FieldInterpretation α} {P : PowerExtension I} {V : PrincipalDomain α}

/-- What relates the two domains of roots, powers, and functions. -/
structure PrincipalValueLaws (I : FieldInterpretation α) (P : PowerExtension I) (V : PrincipalDomain α) : Prop where
  root : ∀ u n, I.rootDefined u n → V.root u n
  pow : ∀ u p, P.powDefined u p → V.pow u p
  pow_int : ∀ u (k : ℤ), V.pow u k → P.powDefined u k
  root_of_pos : ∀ (k : ℤ) n, 0 < k → V.root k n → I.rootDefined k n
  pow_of_pos : ∀ (k : ℤ) p, 0 < k → P.powDefined k p
  arctan : ∀ u, I.arctanDefined u → V.fn .arctan u
  fn : ∀ o u, I.fnDefined o u → V.fn o u
  fn_of_not_isUndefinedOnCut : ∀ o u, o.isUndefinedOnCut = false → V.fn o u → I.fnDefined o u

theorem intCast_mem_slitPlane {k : ℤ} (h : 0 < k) : (k : ℂ) ∈ Complex.slitPlane :=
  Or.inl (by simpa using h)

theorem PrincipalValueLaws.complex : PrincipalValueLaws FieldInterpretation.complex PowerExtension.complex .complex where
  root _ _ h := h.1
  pow _ _ h := h.elim Complex.slitPlane_ne_zero (·.1)
  pow_int _ k h := Or.inr ⟨h, k, rfl⟩
  root_of_pos _ _ hk h := ⟨h, Or.inl (intCast_mem_slitPlane hk)⟩
  pow_of_pos _ _ hk := Or.inl (intCast_mem_slitPlane hk)
  arctan _ h := Complex.slitPlane_ne_zero h
  fn o _ h := by
    cases o <;> first
      | exact h
      | exact trivial
      | exact ⟨Complex.slitPlane_ne_zero h.1, Complex.slitPlane_ne_zero h.2⟩
      | exact h.elim
  fn_of_not_isUndefinedOnCut o _ ho h := by
    cases o <;> first | exact h | cases ho

theorem PrincipalValueLaws.complexWithHeads (E : HeadInterpretation ℂ) :
    PrincipalValueLaws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex :=
  ⟨complex.root, complex.pow, complex.pow_int, complex.root_of_pos, complex.pow_of_pos, complex.arctan, complex.fn,
    complex.fn_of_not_isUndefinedOnCut⟩

theorem exists_evalWithPowers_eq_intCast {env : String → α} : ∀ {e : Expr}, e.isIntegerTerm = true →
    ∃ k : ℤ, evalWithPowers I P env e = k
  | .int k, _ => ⟨k, by simp [evalWithPowers]⟩
  | .app1 .neg a, h => by
    obtain ⟨k, hk⟩ := exists_evalWithPowers_eq_intCast (env := env) (e := a) h
    exact ⟨-k, by simp [evalWithPowers, hk]⟩
  | .app2 .add a b, h => by
    simp only [Expr.isIntegerTerm, Bool.and_eq_true] at h
    obtain ⟨⟨k, hk⟩, l, hl⟩ := And.intro (exists_evalWithPowers_eq_intCast (env := env) h.1) (exists_evalWithPowers_eq_intCast (env := env) h.2)
    exact ⟨k + l, by simp [evalWithPowers, hk, hl]⟩
  | .app2 .sub a b, h => by
    simp only [Expr.isIntegerTerm, Bool.and_eq_true] at h
    obtain ⟨⟨k, hk⟩, l, hl⟩ := And.intro (exists_evalWithPowers_eq_intCast (env := env) h.1) (exists_evalWithPowers_eq_intCast (env := env) h.2)
    exact ⟨k - l, by simp [evalWithPowers, hk, hl]⟩
  | .app2 .mul a b, h => by
    simp only [Expr.isIntegerTerm, Bool.and_eq_true] at h
    obtain ⟨⟨k, hk⟩, l, hl⟩ := And.intro (exists_evalWithPowers_eq_intCast (env := env) h.1) (exists_evalWithPowers_eq_intCast (env := env) h.2)
    exact ⟨k * l, by simp [evalWithPowers, hk, hl]⟩

theorem exists_pos_of_isPositiveInteger {env : String → α} {e : Expr} (h : e.isPositiveInteger = true) :
    ∃ k : ℤ, 0 < k ∧ evalWithPowers I P env e = k := by
  cases e <;> simp only [Expr.isPositiveInteger, Bool.false_eq_true] at h
  exact ⟨_, of_decide_eq_true h, by simp [evalWithPowers]⟩

/-- Off all cuts, an expression has its principal value. -/
theorem hasValueOffCuts_of_definedWithPowers_and (L : PrincipalValueLaws I P V) (varying : List String)
    (env : String → α) (e : Expr) :
    (DefinedWithPowers I P env e → HasValueOffCuts I P V varying env e) ∧
      (DefinedArgumentsWithPowers I P env e → ArgumentsHaveValuesOffCuts I P V varying env e) := by
  induction e with
  | var | int | const | nil => simp [DefinedWithPowers, HasValueOffCuts, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]
  | app1 o a ih =>
    refine ⟨?_, by simp [DefinedArgumentsWithPowers]⟩
    cases hv : a.variesWith varying <;> cases o <;> simp only [DefinedWithPowers, HasValueOffCuts, hv] <;> first
      | exact ih.1
      | exact And.imp_left ih.1
      | exact And.imp ih.1 (L.arctan _)
      | exact And.imp ih.1 (L.fn _ _)
  | app2 o a b iha ihb =>
    refine ⟨?_, by simp [DefinedArgumentsWithPowers]⟩
    cases o with
    | root =>
      simp only [DefinedWithPowers, HasValueOffCuts]
      refine fun h => ⟨iha.1 h.1, ihb.1 h.2.1, ?_⟩
      cases a.variesWith varying
      · exact L.root _ _ h.2.2
      · exact h.2.2
    | _ =>
      simp only [DefinedWithPowers, HasValueOffCuts]
      first | exact And.imp iha.1 ihb.1 | exact And.imp iha.1 (And.imp_left ihb.1)
  | pow a e iha ihe =>
    refine ⟨?_, by simp [DefinedArgumentsWithPowers]⟩
    simp only [DefinedWithPowers, HasValueOffCuts]
    refine fun h => ⟨iha.1 h.1, ihe.1 h.2.1, h.2.2.imp_right fun h => ?_⟩
    cases a.variesWith varying
    · exact L.pow _ _ h
    · exact h
  | cons a r iha ihr =>
    exact ⟨by simp [DefinedWithPowers], by
      simp only [DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]; exact And.imp iha.1 ihr.2⟩
  | head s a ih | fn s a ih =>
    exact ⟨by simp only [DefinedWithPowers, HasValueOffCuts]; exact And.imp_left ih.2, by simp [DefinedArgumentsWithPowers]⟩
  | bind s x b a _ ih =>
    exact ⟨by simp only [DefinedWithPowers, HasValueOffCuts]; exact And.imp_left ih.2, by simp [DefinedArgumentsWithPowers]⟩

theorem hasValueOffCuts_of_definedWithPowers (L : PrincipalValueLaws I P V) (varying : List String)
    {env : String → α} {e : Expr} (h : DefinedWithPowers I P env e) : HasValueOffCuts I P V varying env e :=
  (hasValueOffCuts_of_definedWithPowers_and L varying env e).1 h

/-- Without roots and non-integer powers of constants the two domains agree. -/
theorem definedWithPowers_of_hasValueOffCuts_and (L : PrincipalValueLaws I P V) (varying : List String)
    (env : String → α) (e : Expr) : e.hasNoConstantBases varying = true →
    (HasValueOffCuts I P V varying env e → DefinedWithPowers I P env e) ∧
      (ArgumentsHaveValuesOffCuts I P V varying env e → DefinedArgumentsWithPowers I P env e) := by
  induction e with
  | var | int | const | nil => simp [DefinedWithPowers, HasValueOffCuts, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]
  | app1 o a ih =>
    intro hb
    simp only [Expr.hasNoConstantBases, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
    obtain ⟨hb, ho⟩ := hb
    have ih := ih hb
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases hv : a.variesWith varying
    · have ho := ho.resolve_right (by simp [hv])
      cases o <;> simp only [DefinedWithPowers, HasValueOffCuts, hv] <;> first
        | exact ih.1
        | exact And.imp_left ih.1
        | exact And.imp ih.1 (L.fn_of_not_isUndefinedOnCut _ _ ho)
        | cases ho
    · cases o <;> simp only [DefinedWithPowers, HasValueOffCuts, hv] <;> first | exact ih.1 | exact And.imp_left ih.1
  | app2 o a b iha ihb =>
    intro hb
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases o with
    | root =>
      simp only [Expr.hasNoConstantBases, Bool.and_eq_true, Bool.or_eq_true] at hb
      simp only [DefinedWithPowers, HasValueOffCuts]
      refine fun h => ⟨(iha hb.1.1).1 h.1, (ihb hb.1.2).1 h.2.1, ?_⟩
      have h2 := h.2.2
      cases hv : a.variesWith varying
      · obtain ⟨k, hk, e⟩ := exists_pos_of_isPositiveInteger (I := I) (P := P) (env := env) (hb.2.resolve_left (by simp [hv]))
        simp only [hv] at h2
        rw [e] at h2 ⊢
        exact L.root_of_pos k _ hk h2
      · simpa only [hv] using h2
    | _ =>
      simp only [Expr.hasNoConstantBases, Bool.and_eq_true] at hb
      simp only [DefinedWithPowers, HasValueOffCuts]
      first
        | exact And.imp (iha hb.1).1 (ihb hb.2).1
        | exact And.imp (iha hb.1).1 (And.imp_left (ihb hb.2).1)
  | pow a e iha ihe =>
    intro hb
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    simp only [Expr.hasNoConstantBases, Bool.and_eq_true, Bool.or_eq_true] at hb
    simp only [DefinedWithPowers, HasValueOffCuts]
    refine fun h => ⟨(iha hb.1.1).1 h.1, (ihe hb.1.2).1 h.2.1, h.2.2.imp_right fun h2 => ?_⟩
    cases hv : a.variesWith varying
    · simp only [hv] at h2
      rcases hb.2 with h3 | h3
      · obtain ⟨k, hk, e⟩ := exists_pos_of_isPositiveInteger (I := I) (P := P) (env := env) (h3.resolve_left (by simp [hv]))
        rw [e]
        exact L.pow_of_pos k _ hk
      · obtain ⟨k, e⟩ := exists_evalWithPowers_eq_intCast (I := I) (P := P) (env := env) h3
        rw [e] at h2 ⊢
        exact L.pow_int _ k h2
    · simpa only [hv] using h2
  | cons a r iha ihr =>
    intro hb
    simp only [Expr.hasNoConstantBases, Bool.and_eq_true] at hb
    exact ⟨by simp [HasValueOffCuts], by
      simp only [DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]; exact And.imp (iha hb.1).1 (ihr hb.2).2⟩
  | head s a ih | fn s a ih =>
    intro hb
    exact ⟨by simp only [DefinedWithPowers, HasValueOffCuts]; exact And.imp_left (ih hb).2, by simp [ArgumentsHaveValuesOffCuts]⟩
  | bind s x b a _ ih =>
    intro hb
    exact ⟨by simp only [DefinedWithPowers, HasValueOffCuts]; exact And.imp_left (ih hb).2, by simp [ArgumentsHaveValuesOffCuts]⟩

theorem definedWithPowers_of_hasValueOffCuts (L : PrincipalValueLaws I P V) {varying : List String}
    {env : String → α} {e : Expr} (hb : e.hasNoConstantBases varying = true) (h : HasValueOffCuts I P V varying env e) :
    DefinedWithPowers I P env e :=
  (definedWithPowers_of_hasValueOffCuts_and L varying env e hb).1 h

/-- The functions of a predicate are the same in both readings if every one of them has the same domain. -/
theorem evalBodiesOffCuts_eq {env env' : String → α} {x : String} : ∀ {b : Expr},
    (∀ e ∈ b.elements, ∀ v, evalWithPowers I P (Function.update env x v) e = evalWithPowers I P (Function.update env' x v) e ∧
      (HasValueOffCuts I P V [x] (Function.update env x v) e ↔ DefinedWithPowers I P (Function.update env' x v) e)) →
    evalBodiesOffCuts I P V env x b = evalBodiesAsFunctionsWithPowers I P env' x b ∧
      (HaveValuesSomewhereOffCuts I P V env x b ↔ DefinedSomewhereWithPowers I P env' x b)
  | .cons b bs, h => by
    obtain ⟨h1, h2⟩ := evalBodiesOffCuts_eq (b := bs) fun e he => h e (List.mem_cons_of_mem _ he)
    have h0 := h b List.mem_cons_self
    simp only [evalBodiesOffCuts, evalBodiesAsFunctionsWithPowers, HaveValuesSomewhereOffCuts, DefinedSomewhereWithPowers, h1, h2,
      (h0 _).1, (h0 _).2, and_self]
  | .var _, _ | .int _, _ | .const _, _ | .app1 _ _, _ | .app2 _ _ _, _ | .pow _ _, _ | .nil, _ | .head _ _, _ | .fn _ _, _
  | .bind _ _ _ _, _ => ⟨rfl, Iff.rfl⟩

theorem hasNoConstantBases_of_mem_elements {varying : List String} {e : Expr} : ∀ {b : Expr}, b.hasNoConstantBases varying = true →
    e ∈ b.elements → e.hasNoConstantBases varying = true
  | .cons b bs, hb, he => by
    simp only [Expr.hasNoConstantBases, Bool.and_eq_true] at hb
    rcases List.mem_cons.1 he with rfl | he
    · exact hb.1
    · exact hasNoConstantBases_of_mem_elements hb.2 he
  | .var _, _, he | .int _, _, he | .const _, _, he | .app1 _ _, _, he | .app2 _ _ _, _, he | .pow _ _, _, he | .nil, _, he
  | .head _ _, _, he | .fn _ _, _, he | .bind _ _ _ _, _, he => by cases he

theorem evalBodiesOffCuts_eq_of_hasNoConstantBases (L : PrincipalValueLaws I P V) (env : String → α) {x : String} {b : Expr}
    (hb : b.hasNoConstantBases [x] = true) : evalBodiesOffCuts I P V env x b = evalBodiesAsFunctionsWithPowers I P env x b ∧
      (HaveValuesSomewhereOffCuts I P V env x b ↔ DefinedSomewhereWithPowers I P env x b) :=
  evalBodiesOffCuts_eq fun _ he _ => ⟨rfl, definedWithPowers_of_hasValueOffCuts L (hasNoConstantBases_of_mem_elements hb he),
    hasValueOffCuts_of_definedWithPowers L _⟩

theorem conditionHoldsWithPowers_of_conditionHoldsWithPrincipalValues (L : PrincipalValueLaws I P V) {env : String → α} :
    ∀ {c : Condition}, c.hasNoConstantBases = true → ConditionHoldsWithPrincipalValues I P V env c →
      ConditionHoldsWithPowers I P env c
  | .or _ _, hb, h => by
    simp only [Condition.hasNoConstantBases, Bool.and_eq_true] at hb
    exact h.imp (conditionHoldsWithPowers_of_conditionHoldsWithPrincipalValues L hb.1) (conditionHoldsWithPowers_of_conditionHoldsWithPrincipalValues L hb.2)
  | .ne _ _, hb, h | .gt _ _, hb, h | .eq _ _, hb, h | .ge _ _, hb, h => by
    simp only [Condition.hasNoConstantBases, Bool.and_eq_true] at hb
    exact ⟨definedWithPowers_of_hasValueOffCuts L hb.1 h.1, definedWithPowers_of_hasValueOffCuts L hb.2 h.2.1, h.2.2⟩
  | .int _, hb, h | .nint _, hb, h | .rat _, hb, h | .nrat _, hb, h =>
    ⟨definedWithPowers_of_hasValueOffCuts L hb h.1, h.2⟩
  | .defined _, hb, h => definedWithPowers_of_hasValueOffCuts L hb h
  | .pred _ x b a, hb, h => by
    simp only [Condition.hasNoConstantBases, Bool.and_eq_true] at hb
    obtain ⟨h1, h2⟩ := evalBodiesOffCuts_eq_of_hasNoConstantBases L env hb.1
    simp only [ConditionHoldsWithPrincipalValues, h1, h2] at h
    exact ⟨(definedWithPowers_of_hasValueOffCuts_and L [] env a hb.2).2 h.1, h.2⟩

end Values

end OSR.FractionalPower
