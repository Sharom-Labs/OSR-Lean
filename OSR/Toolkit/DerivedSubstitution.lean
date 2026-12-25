module

public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Core
public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.String
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.TwoLocalFactors

/-! # Substitutions with a computed derivative

RUBI's rules `∫ F dx = C (∫ H dy)[y = g(x)]`, where `g` and `H` are made of powers and roots. The derivative
of `g` is computed (`derivative% (inner r)`), and `H` has values near `g(t)` because it can be derived there
(`derivative% (transformed r)`).

* `InterpretationLaws.substitution_holds_of_symbolicDerivative_near`: `C` is a number near each point.
* `InterpretationLaws.substitution_holds_of_symbolic_derivative`: `C` does not contain the variable. -/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The rule whose result is the substitution `g` of `r`, for `derivative%`. -/
def ruleForSubstitutionVariable (r : CalculusRule) : CalculusRule :=
  { r with result := (r.substs.headD ("", .int 0)).2, integrals := [] }

/-- The rule whose result is the new integrand `H` of `r`, for `derivative%`. -/
def ruleForSubstitutedIntegrand (r : CalculusRule) : CalculusRule :=
  { r with result := (r.integrals.headD ("", .int 0)).2, integrals := [] }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- An expression that can be derived at `t`: its derivative, and its values near `t`. -/
theorem InterpretationLaws.hasDerivAt_exprValue_of_symbolicDerivative [CharZero 𝕜] (L : InterpretationLaws I P) {G : Expr} (G' : Expr) (hG : symbolicDerivative "x" [] G = some G')
    (hx : exponentsAreFreeOfVariable "x" G = true) (env : String → 𝕜) (t : 𝕜) (h : TermIsDefined I P (Function.update env "x" t) G)
    (hs : IsDifferentiableTerm I P "x" (Function.update env "x" t) G) :
    HasDerivAt (fun v => exprValue I P (Function.update env "x" v) G) (exprValue I P (Function.update env "x" t) G') t ∧
      ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) G := by
  have := L.hasDerivAt_symbolicDerivative (ρ := Function.update env "x" t) (holes := []) env (fun _ => id) t (by simp)
    (fun n hn _ => by simp [Function.update_of_ne hn]) (by simp) G G' hG h hs (.of_exponentsAreFreeOfVariable _ hx)
  simpa [assignmentWithIntegralValues] using this

/-- **A substitution with a factor that is constant near each point.** -/
theorem InterpretationLaws.substitution_holds_of_symbolicDerivative_near [CharZero 𝕜] (L : InterpretationLaws I P) {n : String} {cs : List Condition} {F C H g : Expr}
    (g' H' : Expr) (hg : symbolicDerivative "x" [] g = some g') (hH : symbolicDerivative "x" [] H = some H')
    (hx : exponentsAreFreeOfVariable "x" g = true ∧ exponentsAreFreeOfVariable "x" H = true ∧ n ≠ "x" ∧ containsNoIntegral [n] C = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜, TermIsDefined I P (Function.update env "x" t) F →
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F) →
      (TermIsDefined I P (Function.update env "x" t) g ∧ IsDifferentiableTerm I P "x" (Function.update env "x" t) g) ∧
      (TermIsDefined I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H ∧
        IsDifferentiableTerm I P "x" (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H) ∧
      ∃ K : 𝕜, (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F →
          TermIsDefined I P (Function.update env "x" v) C ∧ exprValue I P (Function.update env "x" v) C = K) ∧
        exprValue I P (Function.update env "x" t) F =
          K * (exprValue I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H *
            exprValue I P (Function.update env "x" t) g')) :
    SubstitutionHoldsForAllExponents I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] [(n, g)] := by
  obtain ⟨cg, cH, hn, hC⟩ := hx
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  obtain ⟨⟨g1, g2⟩, ⟨H1, H2⟩, K, hK, e⟩ := h env hc t hF.self_of_nhds hF
  obtain ⟨d1, d2⟩ := L.hasDerivAt_exprValue_of_symbolicDerivative g' hg cg env t g1 g2
  refine ⟨_, _, K, d1, d2, fun v => rfl, (L.hasDerivAt_exprValue_of_symbolicDerivative H' hH cH env _ H1 H2).2, e, ?_⟩
  filter_upwards [hF, hK] with v h1 h2 Φ
  obtain ⟨k1, k2⟩ := h2 h1
  have r := L.exprValue_assignmentWithIntegralValues_of_containsNoIntegral hC env (fun k _ => Φ k (exprValue I P (Function.update env "x" v) g)) v
  refine ⟨⟨r.2.2 k1, trivial⟩, ?_⟩
  change _ * _ = _
  rw [← k2, ← r.1]
  congr 1
  simp [exprValue, evalWithPowers, Function.update_of_ne hn]

/-- **A substitution with a constant factor.** -/
theorem InterpretationLaws.substitution_holds_of_symbolic_derivative [CharZero 𝕜] (L : InterpretationLaws I P) {n : String} {cs : List Condition} {F C H g : Expr}
    (g' H' : Expr) (hg : symbolicDerivative "x" [] g = some g') (hH : symbolicDerivative "x" [] H = some H')
    (hx : exponentsAreFreeOfVariable "x" g = true ∧ exponentsAreFreeOfVariable "x" H = true ∧ n ≠ "x" ∧ isConstantCoefficient "x" [n] C = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜, TermIsDefined I P (Function.update env "x" t) F →
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F) →
      (TermIsDefined I P (Function.update env "x" t) g ∧ IsDifferentiableTerm I P "x" (Function.update env "x" t) g) ∧
      (TermIsDefined I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H ∧
        IsDifferentiableTerm I P "x" (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H) ∧
      TermIsDefined I P (Function.update env "x" t) C ∧
        exprValue I P (Function.update env "x" t) F = exprValue I P (Function.update env "x" t) C *
          (exprValue I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H *
            exprValue I P (Function.update env "x" t) g')) :
    SubstitutionHoldsForAllExponents I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] [(n, g)] := by
  obtain ⟨cg, cH, hn, hC⟩ := hx
  have hf : ∀ m ∈ C.varList, m ≠ "x" ∧ m ∉ [n] := fun m hm => by
    simpa [isConstantCoefficient] using List.all_eq_true.1 hC m hm
  refine L.substitution_holds_of_symbolicDerivative_near g' H' hg hH ⟨cg, cH, hn, List.all_eq_true.2 fun m hm => by
    simpa using (hf m hm).2⟩ fun env hc t hF hN => ?_
  obtain ⟨h1, h2, h3, e⟩ := h env hc t hF hN
  refine ⟨h1, h2, _, .of_forall fun v _ => ?_, e⟩
  have := L.exprValue_congr_assignment (ρ := Function.update env "x" v) (ρ' := Function.update env "x" t) C fun m hm => by
    simp [Function.update_of_ne (hf m hm).1]
  exact ⟨this.2.2 h3, this.1⟩

/-- **A substitution without a factor.** -/
theorem InterpretationLaws.substitution_holds_of_symbolicDerivative_without_factor [CharZero 𝕜] (L : InterpretationLaws I P) {n : String} {cs : List Condition} {F H g : Expr}
    (g' H' : Expr) (hg : symbolicDerivative "x" [] g = some g') (hH : symbolicDerivative "x" [] H = some H')
    (hx : exponentsAreFreeOfVariable "x" g = true ∧ exponentsAreFreeOfVariable "x" H = true ∧ n ≠ "x")
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜, TermIsDefined I P (Function.update env "x" t) F →
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F) →
      (TermIsDefined I P (Function.update env "x" t) g ∧ IsDifferentiableTerm I P "x" (Function.update env "x" t) g) ∧
      (TermIsDefined I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H ∧
        IsDifferentiableTerm I P "x" (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H) ∧
        exprValue I P (Function.update env "x" t) F =
          exprValue I P (Function.update env "x" (exprValue I P (Function.update env "x" t) g)) H *
            exprValue I P (Function.update env "x" t) g') :
    SubstitutionHoldsForAllExponents I P "x" cs F (.var n) [(n, H)] [(n, g)] := by
  obtain ⟨cg, cH, hn⟩ := hx
  refine L.substitution_holds_near_point fun env hc t hF => ?_
  obtain ⟨⟨g1, g2⟩, ⟨H1, H2⟩, e⟩ := h env hc t hF.self_of_nhds hF
  obtain ⟨d1, d2⟩ := L.hasDerivAt_exprValue_of_symbolicDerivative g' hg cg env t g1 g2
  refine ⟨_, _, 1, d1, d2, fun v => rfl, (L.hasDerivAt_exprValue_of_symbolicDerivative H' hH cH env _ H1 H2).2, by rw [e, one_mul],
    .of_forall fun v Φ => ⟨trivial, ?_⟩⟩
  simp [exprValue, evalWithPowers, Function.update_of_ne hn]

/-- A radicand `a + b x ^ (n + 1)` is not 0 where the root has values around `t`, if `a ≠ 0`. -/
theorem InterpretationLawsNearPoint.radicand_add_mul_pow_succ_ne_zero [CharZero 𝕜] (O : InterpretationLawsNearPoint I P) {f : 𝕜 → 𝕜} {a b t : 𝕜} (n : ℕ)
    (hd : ∀ᶠ y in 𝓝 t, I.rootDefined (f y) 2) (hf : ∀ y, f y = a + b * y ^ (n + 1)) (ha : a ≠ 0) : f t ≠ 0 := by
  by_cases hb : b = 0
  · rwa [hf, hb, zero_mul, add_zero]
  · exact O.base_ne_zero_of_eventually_pow_defined n hd hf ha hb

/-- A radicand `a + b x ^ 2` is not 0 where the root has values around `t ≠ 0`. -/
theorem InterpretationLawsNearPoint.radicand_add_mul_sq_ne_zero [CharZero 𝕜] (O : InterpretationLawsNearPoint I P) {f : 𝕜 → 𝕜} {a b t : 𝕜}
    (hd : ∀ᶠ y in 𝓝 t, I.rootDefined (f y) 2) (hf : ∀ y, f y = a + b * y ^ 2) (h : a ≠ 0 ∨ b ≠ 0) (ht : t ≠ 0) :
    f t ≠ 0 := by
  by_cases hb : b = 0
  · rw [hf, hb, zero_mul, add_zero]
    exact h.resolve_right (not_not.2 hb)
  · by_cases ha : a = 0
    · rw [hf, ha, zero_add]
      exact mul_ne_zero hb (pow_ne_zero 2 ht)
    · exact O.base_ne_zero_of_eventually_pow_defined 1 hd hf ha hb

/-- The conditions, the integrand, and the goal of `InterpretationLaws.substitution_holds_of_symbolic_derivative`, as statements about numbers. -/
macro "read_derived" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| (
  read_rule $[$loc]?
  try simp only [IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    String.reduceEq, or_false, false_or, or_true, true_or, forall_const, true_and, and_true, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, false_and, IsEmpty.forall_iff, reduceIte, ne_eq, zpow_neg_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, zpow_neg, zpow_ofNat, pow_one] $[$loc]?
  try read_rule $[$loc]?))

/-- An equation between rational expressions whose denominators are known not to be zero. -/
macro "rational" : tactic => `(tactic| first | ring1 | (field_simp <;> ring1))

/-- `rational`, where some factors have names. -/
macro "rational" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| first
  | rational
  | (field_simp <;> simp only [$hs,*] <;> ring1)
  | (field_simp <;> simp only [$hs,*] <;> field_simp <;> ring1)
  | (simp only [$hs,*] <;> field_simp <;> ring1))

/-- Every conjunction among the hypotheses, in parts. -/
macro "split_hypotheses" : tactic => `(tactic| try casesm* _ ∧ _)

/-- What `InterpretationLaws.substitution_holds_of_symbolic_derivative` asks for: the domains are among the hypotheses. In the equation that remains,
the denominators get their factors (`es`) and the radicands become squares (`hs`). -/
macro "substitution_goals" "[" es:Lean.Parser.Tactic.simpLemma,* "]" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic => `(tactic| (
  repeat' apply And.intro
  any_goals first | assumption | trivial
  all_goals try simp only [$es,*]
  all_goals try simp only [$hs,*]))

end OSR.Toolkit
