module

public import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.AcrossThinCuts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-! # Local analyticity of arithmetic expressions with constant exponents

A certificate restricts only the varying operations. A parameter expression
can contain any head, since its value and definedness do not change with `x`.
-/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Filter Topology

/-- Trigonometric and hyperbolic operations without branch choices. Their
poles are still excluded by `DefinedWithPowers`. -/
inductive MeromorphicUnary : UnaryOperation → Prop
  | sin : MeromorphicUnary .sin
  | cos : MeromorphicUnary .cos
  | tan : MeromorphicUnary .tan
  | cot : MeromorphicUnary .cot
  | sech : MeromorphicUnary .sech
  | csch : MeromorphicUnary .csch
  | coth : MeromorphicUnary .coth

/-- Arithmetic operations that preserve analyticity at points of definedness. -/
inductive AnalyticPowerExpression (x : String) : Expr → Prop
  | parameter {a : Expr} : x ∉ a.varList → AnalyticPowerExpression x a
  | independentVariable : AnalyticPowerExpression x (.var x)
  | neg {a : Expr} : AnalyticPowerExpression x a → AnalyticPowerExpression x (.app1 .neg a)
  | add {a b : Expr} : AnalyticPowerExpression x a → AnalyticPowerExpression x b → AnalyticPowerExpression x (.app2 .add a b)
  | sub {a b : Expr} : AnalyticPowerExpression x a → AnalyticPowerExpression x b → AnalyticPowerExpression x (.app2 .sub a b)
  | mul {a b : Expr} : AnalyticPowerExpression x a → AnalyticPowerExpression x b → AnalyticPowerExpression x (.app2 .mul a b)
  | div {a b : Expr} : AnalyticPowerExpression x a → AnalyticPowerExpression x b → AnalyticPowerExpression x (.app2 .div a b)
  | meromorphic {o a} : MeromorphicUnary o → AnalyticPowerExpression x a → AnalyticPowerExpression x (.app1 o a)
  | pow {a q : Expr} : AnalyticPowerExpression x a → x ∉ q.varList → AnalyticPowerExpression x (.pow a q)

/-- A certified expression is analytic and remains defined near each point of
its domain in the complex fractional-power semantics. -/
theorem AnalyticPowerExpression.local_complex {E : HeadInterpretation ℂ} {x : String} {a : Expr}
    (ha : AnalyticPowerExpression x a) (env : String → ℂ) (t : ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    DefinedWithPowers I P (Function.update env x t) a →
      AnalyticAt ℂ (fun v => evalWithPowers I P (Function.update env x v) a) t ∧
      ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) a := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have param (b : Expr) (hx : x ∉ b.varList) (v : ℂ) :=
    evalWithPowers_and_definedWithPowers_congr I P b (ρ := Function.update env x v) (ρ' := env)
      (fun n hn => Function.update_of_ne (show n ≠ x from fun he => hx (he ▸ hn)) _ _)
  dsimp only
  induction ha with
  | parameter hb =>
    intro hd
    refine ⟨?_, Eventually.of_forall fun v => (param _ hb v).2.1.2 ((param _ hb t).2.1.1 hd)⟩
    rename_i b
    have he : (fun v => evalWithPowers I P (Function.update env x v) b) =
        fun _ => evalWithPowers I P env b := funext fun v => (param b hb v).1.1
    exact he.symm ▸ analyticAt_const
  | independentVariable =>
    intro _
    simp only [evalWithPowers, Function.update_self, DefinedWithPowers, eventually_true, and_true]
    exact analyticAt_id
  | neg _ ih =>
    intro hd
    exact ⟨(ih hd).1.neg, (ih hd).2⟩
  | add _ _ ih₁ ih₂ =>
    intro hd
    exact ⟨(ih₁ hd.1).1.add (ih₂ hd.2).1, (ih₁ hd.1).2.and (ih₂ hd.2).2⟩
  | sub _ _ ih₁ ih₂ =>
    intro hd
    exact ⟨(ih₁ hd.1).1.sub (ih₂ hd.2).1, (ih₁ hd.1).2.and (ih₂ hd.2).2⟩
  | mul _ _ ih₁ ih₂ =>
    intro hd
    exact ⟨(ih₁ hd.1).1.mul (ih₂ hd.2).1, (ih₁ hd.1).2.and (ih₂ hd.2).2⟩
  | div _ _ ih₁ ih₂ =>
    intro hd
    exact ⟨(ih₁ hd.1).1.div (ih₂ hd.2.1).1 hd.2.2,
      (ih₁ hd.1).2.and ((ih₂ hd.2.1).2.and ((ih₂ hd.2.1).1.continuousAt.eventually_ne hd.2.2))⟩
  | @meromorphic o a ho _ ih =>
    let f := fun v : ℂ => evalWithPowers I P (Function.update env x v) a
    have quotient {g k : ℂ → ℂ} (hg : AnalyticAt ℂ g t) (hk : AnalyticAt ℂ k t) (h0 : k t ≠ 0)
        (hd : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) a) :
        AnalyticAt ℂ (fun v => g v / k v) t ∧
          ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) a ∧ k v ≠ 0 :=
      ⟨hg.div hk h0, hd.and (hk.continuousAt.eventually_ne h0)⟩
    cases ho with
    | sin =>
      intro hd
      obtain ⟨h, hd⟩ := ih hd
      exact ⟨(Complex.analyticAt_sin (x := f t)).comp h, hd⟩
    | cos =>
      intro hd
      obtain ⟨h, hd⟩ := ih hd
      exact ⟨(Complex.analyticAt_cos (x := f t)).comp h, hd⟩
    | tan =>
      intro hd
      obtain ⟨h, he⟩ := ih hd.1
      exact quotient (Complex.analyticAt_sin.comp h) (Complex.analyticAt_cos.comp h) hd.2 he
    | cot =>
      intro hd
      obtain ⟨h, he⟩ := ih hd.1
      exact quotient (Complex.analyticAt_cos.comp h) (Complex.analyticAt_sin.comp h) hd.2 he
    | sech =>
      intro hd
      obtain ⟨h, he⟩ := ih hd.1
      exact quotient analyticAt_const (Complex.analyticAt_cosh.comp h) hd.2 he
    | csch =>
      intro hd
      obtain ⟨h, he⟩ := ih hd.1
      exact quotient analyticAt_const (Complex.analyticAt_sinh.comp h) hd.2 he
    | coth =>
      intro hd
      obtain ⟨h, he⟩ := ih hd.1
      exact quotient (Complex.analyticAt_cosh.comp h) (Complex.analyticAt_sinh.comp h) hd.2 he
  | @pow a q _ hq ih =>
    intro hd
    let f := fun v : ℂ => evalWithPowers I P (Function.update env x v) a
    let p := evalWithPowers I P env q
    obtain ⟨haf, hae⟩ := ih hd.1
    have hqv (v : ℂ) : evalWithPowers I P (Function.update env x v) q = p := (param q hq v).1.1
    have hqd (v : ℂ) : DefinedWithPowers I P (Function.update env x v) q :=
      (param q hq v).2.1.2 ((param q hq t).2.1.1 hd.2.1)
    change AnalyticAt ℂ (fun v => P.pow (f v) (evalWithPowers I P (Function.update env x v) q)) t ∧ _
    simp only [hqv]
    rcases hd.2.2 with ⟨hcl, k, hk, hn⟩ | hp
    · have hk' := (I.toInt?_eq _ _).1 hk
      rw [hqv] at hk'
      refine ⟨?_, ?_⟩
      · change AnalyticAt ℂ (fun v => f v ^ p) t
        rw [hk', show (fun v => f v ^ (k:ℂ)) = f ^ k by funext v; exact Complex.cpow_intCast _ _]
        by_cases hneg : k < 0
        · exact haf.zpow (hn hneg)
        · exact haf.zpow_nonneg (le_of_not_gt hneg)
      · have he : ∀ᶠ v in 𝓝 t, k < 0 → f v ≠ 0 := by
          by_cases hneg : k < 0
          · exact (haf.continuousAt.eventually_ne (hn hneg)).mono fun _ h _ => h
          · exact Eventually.of_forall fun _ hv => False.elim (hneg hv)
        filter_upwards [hae, he] with v hv hne
        exact ⟨hv, hqd v, .inl ⟨hcl, k, by rw [hqv, hk']; exact I.toInt?_cast k, hne⟩⟩
    · rw [hqv] at hp
      refine ⟨analyticAt_cpow_const_of_defined haf hp, ?_⟩
      filter_upwards [hae, haf.continuousAt (L.pow.defined_nhds _ _ hp)] with v hv hw
      exact ⟨hv, hqd v, .inr (by rwa [hqv])⟩

/-- For an arithmetic factor and integrands, extending a reduction across its
cuts only needs definedness of the new expressions on the old integrand domain. -/
theorem reduction_holds_across_thin_complex_cuts_of_analytic_power_expressions
    {E : HeadInterpretation ℂ} {cs ds : List Condition} {F C H : Expr} {n : String} {es : List Expr}
    (hn : n ≠ "x" ∧ containsNoIntegral [n] C = true)
    (hF : AnalyticPowerExpression "x" F) (hC : AnalyticPowerExpression "x" C) (hH : AnalyticPowerExpression "x" H) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ env : String → ℂ, AllConditionsHold I P env ds → ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
    BranchCutsAreThin I P "x" cs F es →
    ReductionHoldsForAllExponents I P "x" cs (undefinedOnBranchCutsOf F es) (.app2 .mul C (.var n)) [(n,H)] →
    (∀ env : String → ℂ, AllConditionsHold I P env ds → ∀ t : ℂ,
      DefinedWithPowers I P (Function.update env "x" t) F →
      DefinedWithPowers I P (Function.update env "x" t) C ∧ DefinedWithPowers I P (Function.update env "x" t) H) →
    ReductionHoldsForAllExponents I P "x" ds F (.app2 .mul C (.var n)) [(n,H)] := by
  dsimp only
  intro hcs ht hold hdom
  let L := InterpretationLaws.complexWithHeads E
  refine reduction_holds_across_thin_complex_cuts_of_factor L hn hcs ht hold fun env hc t hnear => ?_
  have hf := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hnear.self_of_nhds
  obtain ⟨hc',hh⟩ := hdom env hc t hf
  refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hc',
    (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hh, ?_, ?_, ?_⟩
  · simpa only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using (hC.local_complex (E := E) env t hc').1
  · simpa only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using (hH.local_complex (E := E) env t hh).1.continuousAt
  · simpa only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using (hF.local_complex (E := E) env t hf).1.continuousAt

/-- Certify a literal arithmetic expression. The certificate does not assert
that any operation is defined; that is a separate hypothesis. -/
macro "analytic_power_expression" : tactic => `(tactic|
  repeat' first
    | exact AnalyticPowerExpression.parameter (by decide)
    | exact AnalyticPowerExpression.independentVariable
    | apply AnalyticPowerExpression.neg
    | apply AnalyticPowerExpression.add
    | apply AnalyticPowerExpression.sub
    | apply AnalyticPowerExpression.mul
    | apply AnalyticPowerExpression.div
    | refine AnalyticPowerExpression.pow ?_ (by decide)
    | refine AnalyticPowerExpression.meromorphic (by constructor) ?_)

end OSR.Toolkit
