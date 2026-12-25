module

public import OSR.FractionalPower.Toolkit
import Mathlib.Data.String.Basic
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# Rules whose integrand is literally `H[g(x)]`

Many Rubi rules only undo a linear substitution: `∫ H[a + b x] dx = (1/b) · (∫ H[y] dy)[y = a + b x]`,
where the integrand is the residual integrand `H` with `a + b x` written for `x`.

* `Expr.instantiate x e g` writes `g` for the variable `x` in `e`; `Expr.instantiable x e` says that
  every bound variable in `e` is `x` itself, so that no `x` is free under a binder.
* `evalWithPowers_instantiate` and `definedWithPowers_of_instantiate` relate the value and the domain of
  `H[g(x)]` to those of `H` at the value of `g`.
* `substitutionHoldsForAllExponents_linear` proves such a rule for every `H`; the integrand is never unfolded.
-/

namespace OSR

/-- `e` with `g` in place of the variable `x`; the bodies of a binder over `x` do not change. -/
def Expr.instantiate (x : String) (e g : Expr) : Expr :=
  match e with
  | .var n => if n = x then g else .var n
  | .int z => .int z
  | .const c => .const c
  | .app1 o a => .app1 o (a.instantiate x g)
  | .app2 o a b => .app2 o (a.instantiate x g) (b.instantiate x g)
  | .pow a e => .pow (a.instantiate x g) (e.instantiate x g)
  | .nil => .nil
  | .cons a b => .cons (a.instantiate x g) (b.instantiate x g)
  | .head s a => .head s (a.instantiate x g)
  | .fn f a => .fn f (a.instantiate x g)
  | .bind s y b a => .bind s y b (a.instantiate x g)

/-- Every binder in `e` binds `x`. -/
def Expr.instantiable (x : String) : Expr → Bool
  | .var _ | .int _ | .const _ | .nil => true
  | .app1 _ a | .head _ a | .fn _ a => a.instantiable x
  | .app2 _ a b | .pow a b | .cons a b => a.instantiable x && b.instantiable x
  | .bind _ y _ a => y = x && a.instantiable x

end OSR

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

theorem closed_instantiate {x : String} {g : Expr} (hg : g.closed = false) (e : Expr) :
    (e.instantiate x g).closed = e.closed := by
  induction e with
  | var n => by_cases h : n = x <;> simp [Expr.instantiate, h, hg]
  | app1 o a ih => simp [Expr.instantiate, ih]
  | app2 o a b iha ihb => simp [Expr.instantiate, iha, ihb]
  | pow a b iha ihb => simp [Expr.instantiate, iha, ihb]
  | _ => simp [Expr.instantiate]

section

variable {α : Type} [Field α] {I : FieldInterpretation α} {P : PowerExtension I} {x : String} {g : Expr}

theorem evalBodies_update (env : String → α) (w : α) (b : Expr) :
    evalBodies I (Function.update env x w) x b = evalBodies I env x b := by
  induction b with
  | cons a b _ ih => simp [evalBodies, ih]
  | _ => simp [evalBodies]

theorem evalBodiesAsFunctions_update (env : String → α) (w : α) (b : Expr) :
    evalBodiesAsFunctions I (Function.update env x w) x b = evalBodiesAsFunctions I env x b := by
  induction b with
  | cons a b _ ih => simp [evalBodiesAsFunctions, ih]
  | _ => simp [evalBodiesAsFunctions]

theorem definedSomewhere_update (env : String → α) (w : α) (b : Expr) :
    DefinedSomewhere I (Function.update env x w) x b ↔ DefinedSomewhere I env x b := by
  induction b with
  | cons a b _ ih => simp [DefinedSomewhere, ih]
  | _ => simp [DefinedSomewhere]

theorem evalArgumentsWithPowers_of_not_isArgList (env : String → α) (hg : g.isArgList = false) :
    evalArgumentsWithPowers I P env g = [] := by
  cases g <;> simp_all [evalArgumentsWithPowers, Expr.isArgList]

theorem evalWithPowers_instantiate (hg : g.isArgList = false) (env : String → α) (v : α) (e : Expr)
    (he : e.instantiable x) :
    evalWithPowers I P (Function.update env x (evalWithPowers I P (Function.update env x v) g)) e =
        evalWithPowers I P (Function.update env x v) (e.instantiate x g) ∧
      evalArgumentsWithPowers I P (Function.update env x (evalWithPowers I P (Function.update env x v) g)) e =
        evalArgumentsWithPowers I P (Function.update env x v) (e.instantiate x g) := by
  induction e with
  | var n =>
    by_cases h : n = x
    · subst h
      simp [Expr.instantiate, evalWithPowers, evalArgumentsWithPowers, evalArgumentsWithPowers_of_not_isArgList _ hg]
    · simp [Expr.instantiate, h, evalWithPowers, evalArgumentsWithPowers]
  | const c => cases c; simp [Expr.instantiate, evalWithPowers, evalArgumentsWithPowers]
  | app1 o a ih =>
    have ih := ih (by simpa [Expr.instantiable] using he)
    cases o <;> simp [Expr.instantiate, evalWithPowers, evalArgumentsWithPowers, ih.1]
  | app2 o a b iha ihb =>
    simp only [Expr.instantiable, Bool.and_eq_true] at he
    cases o <;> simp [Expr.instantiate, evalWithPowers, evalArgumentsWithPowers, (iha he.1).1, (ihb he.2).1]
  | pow a b iha ihb =>
    simp only [Expr.instantiable, Bool.and_eq_true] at he
    simp [Expr.instantiate, evalWithPowers, evalArgumentsWithPowers, (iha he.1).1, (ihb he.2).1]
  | cons a b iha ihb =>
    simp only [Expr.instantiable, Bool.and_eq_true] at he
    simp [Expr.instantiate, evalWithPowers, evalArgumentsWithPowers, (iha he.1).1, (ihb he.2).2]
  | head s a ih => simp [Expr.instantiate, evalWithPowers, evalArgumentsWithPowers, (ih he).2]
  | fn s a ih => simp [Expr.instantiate, evalWithPowers, evalArgumentsWithPowers, (ih he).2]
  | bind s y b a ihb ih =>
    simp only [Expr.instantiable, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨rfl, he⟩ := he
    simp [Expr.instantiate, evalWithPowers, evalArgumentsWithPowers, (ih he).2, evalBodies_update]
  | _ => simp [Expr.instantiate, evalWithPowers, evalArgumentsWithPowers]

/-- Where `H[g(x)]` is defined, `H` is defined at the value of `g`. -/
theorem definedWithPowers_of_instantiate (hg : g.isArgList = false) (hc : g.closed = false)
    (env : String → α) (v : α) (e : Expr) (he : e.instantiable x) :
    (DefinedWithPowers I P (Function.update env x v) (e.instantiate x g) →
        DefinedWithPowers I P (Function.update env x (evalWithPowers I P (Function.update env x v) g)) e) ∧
      (DefinedArgumentsWithPowers I P (Function.update env x v) (e.instantiate x g) →
        DefinedArgumentsWithPowers I P (Function.update env x (evalWithPowers I P (Function.update env x v) g)) e) := by
  have V := fun e (he : e.instantiable x) => evalWithPowers_instantiate (I := I) (P := P) hg env v e he
  induction e with
  | var n =>
    refine ⟨fun _ => trivial, fun h => ?_⟩
    by_cases hn : n = x
    · subst hn
      cases g <;> simp_all [Expr.instantiate, DefinedArgumentsWithPowers, Expr.isArgList]
    · simp [Expr.instantiate, hn, DefinedArgumentsWithPowers] at h
  | app1 o a ih =>
    have he : a.instantiable x := by simpa [Expr.instantiable] using he
    refine ⟨?_, by simp [Expr.instantiate, DefinedArgumentsWithPowers]⟩
    cases o <;> simp only [Expr.instantiate, DefinedWithPowers, (V a he).1] <;>
      first | exact (ih he).1 | exact And.imp_left (ih he).1
  | app2 o a b iha ihb =>
    simp only [Expr.instantiable, Bool.and_eq_true] at he
    refine ⟨?_, by simp [Expr.instantiate, DefinedArgumentsWithPowers]⟩
    cases o <;> simp only [Expr.instantiate, DefinedWithPowers, (V a he.1).1, (V b he.2).1] <;>
      first
      | exact And.imp (iha he.1).1 (ihb he.2).1
      | exact And.imp (iha he.1).1 (And.imp_left (ihb he.2).1)
  | pow a b iha ihb =>
    simp only [Expr.instantiable, Bool.and_eq_true] at he
    refine ⟨?_, by simp [Expr.instantiate, DefinedArgumentsWithPowers]⟩
    simp only [Expr.instantiate, DefinedWithPowers, (V a he.1).1, (V b he.2).1, closed_instantiate hc]
    exact And.imp (iha he.1).1 (And.imp_left (ihb he.2).1)
  | cons a b iha ihb =>
    simp only [Expr.instantiable, Bool.and_eq_true] at he
    exact ⟨by simp [Expr.instantiate, DefinedWithPowers], And.imp (iha he.1).1 (ihb he.2).2⟩
  | head s a ih =>
    refine ⟨?_, by simp [Expr.instantiate, DefinedArgumentsWithPowers]⟩
    simp only [Expr.instantiate, DefinedWithPowers, (V a he).2]
    exact And.imp_left (ih he).2
  | fn s a ih =>
    refine ⟨?_, by simp [Expr.instantiate, DefinedArgumentsWithPowers]⟩
    simp only [Expr.instantiate, DefinedWithPowers, (V a he).2]
    exact And.imp_left (ih he).2
  | bind s y b a ihb ih =>
    simp only [Expr.instantiable, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨rfl, he⟩ := he
    refine ⟨?_, by simp [Expr.instantiate, DefinedArgumentsWithPowers]⟩
    simp only [Expr.instantiate, DefinedWithPowers, (V a he).2, definedSomewhere_update, evalBodiesAsFunctions_update]
    exact And.imp_left (ih he).2
  | _ => simp [Expr.instantiate, DefinedWithPowers, DefinedArgumentsWithPowers]

end

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `∫ H[a + b x] dx = (1/b) · (∫ H[y] dy)[y = a + b x]` for `b ≠ 0`. -/
theorem substitutionHoldsForAllExponents_linear [CompleteSpace 𝕜] (K : PowerDerivativeLaws I P) (a b : String)
    {x n : String} {cs : List Condition} {F H : Expr} (hF : F = H.instantiate x
      (.app2 .add (.var a) (.app2 .mul (.var b) (.var x)))) (hH : H.instantiable x = true)
    (hb : .ne (.var b) (.int 0) ∈ cs) (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide)
    (hbn : b ≠ n := by decide) (hnx : n ≠ x := by decide) :
    SubstitutionHoldsForAllExponents I P x cs F
      (.app2 .mul (.app2 .mul (.int 1) (.pow (.var b) (.int (-1)))) (.var n)) [(n, H)]
      [(n, .app2 .add (.var a) (.app2 .mul (.var b) (.var x)))] := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hd => ⟨(env b)⁻¹, env b, ?_⟩
  have hb0 : env b ≠ 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs _ hb
  subst hF
  refine ⟨.of_forall fun v => by simp [DefinedWithPowers], ?_, hb0,
    hd.mono fun v hv => (definedWithPowers_of_instantiate rfl rfl env v H hH).1 hv, ?_, fun Φ v => ?_⟩
  · simpa [evalWithPowers, hax, hbx] using hasStrictDerivAt_affine (env a) (env b) t
  · rw [(evalWithPowers_instantiate rfl env t H hH).1, mul_comm, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
  · simp [DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hbx, hbn, hnx, hax, hb0, K.pow_neg_one]

end OSR.FractionalPower
