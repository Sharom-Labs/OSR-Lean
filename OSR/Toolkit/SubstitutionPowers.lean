module

public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Core
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReadsDerivative
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Substitutions `y = y(x)` in powers of an unknown function

RUBI's rules `∫ q y'(x) H(y(x)) dx = q (∫ H(y) dy)[y = y(x)]` for an `H` made of powers. A power has a value on
an open set, so `H` has values near `y(t)` whenever it has one there, also where `y'(t) = 0`; no condition on `y`
is necessary.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A power of a continuous function has values near a point where it has one. -/
theorem InterpretationLaws.eventually_powDefined (L : InterpretationLaws I P) {f : 𝕜 → 𝕜} {t p : 𝕜} (hf : ContinuousAt f t) (h : P.powDefined (f t) p) :
    ∀ᶠ v in 𝓝 t, P.powDefined (f v) p :=
  hf.eventually (L.pow.defined_nhds _ _ h)

theorem InterpretationLaws.pow_continuousAt (L : InterpretationLaws I P) {f : 𝕜 → 𝕜} {t p : 𝕜} (hf : ContinuousAt f t)
    (h : P.powDefined (f t) p) : ContinuousAt (fun v => P.pow (f v) p) t :=
  (L.pow.deriv _ _ h).continuousAt.comp hf

/-- A rule `∫ F dx = c (∫ H dy)[y = f(x)]` for an unknown function `f` and an `H` with values on an open set. -/
theorem InterpretationLaws.substitution_holds_for_unknown_function_of_open_domain (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) {n f : String} {cs : List Condition} {F G H : Expr}
    (c : (String → 𝕜) → 𝕜)
    (hF : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v, TermIsDefined I P (Function.update env "x" v) F →
      (I.ext.fnDefined f [v] ∧ I.ext.bindDefined ⟨"calculus1", "diff"⟩
        [⟨fun v => I.ext.fn f [v], fun v => I.ext.fnDefined f [v]⟩] [v]) ∧
      TermIsDefined I P (Function.update env "x" (I.ext.fn f [v])) H ∧
      exprValue I P (Function.update env "x" v) F = c env * (exprValue I P (Function.update env "x" (I.ext.fn f [v])) H *
        I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn f [v]] [v]))
    (hH : ∀ env : String → 𝕜, ∀ w, TermIsDefined I P (Function.update env "x" w) H →
      ∀ᶠ w' in 𝓝 w, TermIsDefined I P (Function.update env "x" w') H)
    (hG : ∀ env : String → 𝕜, ∀ v z, I.ext.fnDefined f [v] →
      TermIsDefined I P (Function.update (fun k => if k = n then z else env k) "x" v) G ∧
      exprValue I P (Function.update (fun k => if k = n then z else env k) "x" v) G = c env * z) :
    SubstitutionHoldsForAllExponents I P "x" cs F G [(n, H)] [(n, .fn f (.args [.var "x"]))] := by
  refine L.substitution_holds_near_point fun env hc t h => ?_
  have h1 := h.mono (hF env hc)
  have k := rd.near (h1.mono fun v hv => hv.1)
  refine ⟨fun v => I.ext.fn f [v], _, c env, k.self_of_nhds, h1.mono fun v hv => ?_, fun v => ?_,
    hH env _ h1.self_of_nhds.2.1, h1.self_of_nhds.2.2, h1.mono fun v hv Φ => ?_⟩
  · read_rule
    exact hv.1.1
  · read_rule
  · have e : (fun k => if k ∈ [n] then Φ k (I.ext.fn f [v]) else env k) =
        fun k => if k = n then Φ n (I.ext.fn f [v]) else env k := by
      funext k
      by_cases hk : k = n <;> simp [hk]
    rw [e]
    exact hG env v _ hv.1.1

/-- `x` is among the bases of the powers `H`: its domain is open. -/
macro "open_powers " L:term : tactic => `(tactic| (
  repeat' first
    | exact Filter.Eventually.of_forall fun _ => trivial
    | exact Filter.Eventually.of_forall fun _ => And.left (And.left (by assumption))
    | (refine Filter.Eventually.and ?_ ?_)
    | (refine InterpretationLaws.eventually_powDefined $L ?_ (by tauto))
    | assumption
    | (refine ContinuousAt.add ?_ ?_)
    | (refine ContinuousAt.mul ?_ ?_)
    | exact continuousAt_const
    | exact continuousAt_id
    | (refine InterpretationLaws.pow_continuousAt $L ?_ (by tauto))))

/-- A rule `∫ F dx = a ∫ H₁ dx + c (∫ H₂ dy)[y = g(x)]`, where only the second integral has a substitution. -/
theorem InterpretationLaws.substitution_holds_in_second_integral (L : InterpretationLaws I P) {x n₁ n₂ : String} {cs : List Condition} {F G H₁ H₂ g : Expr} (hn : n₁ ≠ n₂)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env x v) F) → ∃ (y : 𝕜 → 𝕜) (y' a c : 𝕜),
        HasDerivAt y y' t ∧
        (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env x v) g) ∧
        (∀ v, exprValue I P (Function.update env x v) g = y v) ∧
        (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env x v) H₁) ∧
        (∀ᶠ w in 𝓝 (y t), TermIsDefined I P (Function.update env x w) H₂) ∧
        exprValue I P (Function.update env x t) F =
          a * exprValue I P (Function.update env x t) H₁ + c * (exprValue I P (Function.update env x (y t)) H₂ * y') ∧
        ∀ᶠ v in 𝓝 t, ∀ z₁ z₂ : 𝕜,
          TermIsDefined I P (Function.update (fun k => if k = n₁ then z₁ else if k = n₂ then z₂ else env k) x v) G ∧
          exprValue I P (Function.update (fun k => if k = n₁ then z₁ else if k = n₂ then z₂ else env k) x v) G =
            a * z₁ + c * z₂) :
    SubstitutionHoldsForAllExponents I P x cs F G [(n₁, H₁), (n₂, H₂)] [(n₂, g)] := by
  intro env hc t hF
  obtain ⟨y, y', a, c, hy, hg, e, h1, h2, hv, hG⟩ :=
    h env (L.allConditionsHold_of_conditions hc) t (hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv)
  have hl : List.lookup n₁ [(n₂, g)] = none := by simp [List.lookup, beq_eq_false_iff_ne.2 hn]
  have a1 : ∀ v, substitutedValueAtWithPowers I P env [(n₂, g)] x n₁ v = v := fun v => by simp [substitutedValueAtWithPowers, hl]
  have a2 : ∀ v, substitutedValueAtWithPowers I P env [(n₂, g)] x n₂ v = y v :=
    fun v => by simpa [substitutedValueAtWithPowers] using (L.evalWithPowers_eq_exprValue_and_defined_iff _ g).1.trans (e v)
  have hen : ∀ (Φ : String → 𝕜 → 𝕜) v, assignmentWithSubstitutedIntegralValuesWithPowers I P env [n₁, n₂] [(n₂, g)] Φ x v =
      Function.update (fun k => if k = n₁ then Φ n₁ v else if k = n₂ then Φ n₂ (y v) else env k) x v := by
    intro Φ v
    unfold assignmentWithSubstitutedIntegralValuesWithPowers
    congr 1
    funext k
    by_cases k1 : k = n₁
    · simp [k1, a1]
    · by_cases k2 : k = n₂
      · simp [k2, a2, hn.symm]
      · simp [k1, k2]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨hG.mono fun v hv => ?_, ?_⟩⟩
  · rcases List.mem_cons.1 hi with rfl | hi
    · refine ⟨.of_forall fun v g₁ h₁ => by simp [hl] at h₁, ?_⟩
      simp only [a1]
      exact h1.mono fun w hw => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hw
    · obtain rfl := List.mem_singleton.1 hi
      refine ⟨hg.mono fun v hv g₁ h₁ => ?_, ?_⟩
      · obtain rfl : g = g₁ := by simpa using h₁
        exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv
      · simp only [a2]
        exact h2.mono fun w hw => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hw
  · simp only [List.map_cons, List.map_nil, hen]
    exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hv _ _).1
  · have k1 := hΦ (n₁, H₁) (by simp)
    have k2 := hΦ (n₂, H₂) (by simp)
    simp only [a1] at k1
    simp only [a2] at k2
    have h3 := (k1.const_mul a).fun_add ((k2.comp t hy).const_mul c)
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ H₁).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ H₂).1, ← hv, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1] at h3
    refine h3.congr_of_eventuallyEq (hG.mono fun v hv => ?_)
    simp only [List.map_cons, List.map_nil, hen]
    exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1.trans (hv _ _).2

/-- `read_rule` for powers whose exponent is a product or a sum. -/
macro "read_powers" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| (
  read_rule $[$loc]?
  try simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or, List.mem_singleton,
    reduceIte] $[$loc]?))

/-! ### Two unknown functions, `y = v(x)^A w(x)^B` -/

/-- An integer power of `v^A w^B`. -/
theorem InterpretationLaws.pow_mul_pow_pow_of_integer_exponent (L : InterpretationLaws I P) {v w A B n p q : 𝕜} (hn : ∃ k : ℤ, n = k) (pv : P.powDefined v A)
    (pw : P.powDefined w B) (hp : p = A * n) (hq : q = B * n) :
    P.powDefined (P.pow v A * P.pow w B) n ∧
      P.pow (P.pow v A * P.pow w B) n = P.pow v p * P.pow w q := by
  obtain ⟨k, rfl⟩ := hn
  have h := mul_ne_zero (L.alg.ne_zero _ _ pv) (L.alg.ne_zero _ _ pw)
  exact ⟨L.pow.int_defined _ k h, by
    rw [L.pow.pow_int, mul_zpow, hp, hq, (L.alg.mul_int _ _ k pv).2, (L.alg.mul_int _ _ k pw).2]⟩

/-- A factor of the base of an integer power. -/
theorem InterpretationLaws.mul_pow_of_integer_exponent (L : InterpretationLaws I P) {u z m : 𝕜} (hm : ∃ k : ℤ, m = k) (h : P.powDefined (u * z) m) :
    P.powDefined z m ∧ P.powDefined u m ∧ P.pow (u * z) m = P.pow u m * P.pow z m := by
  obtain ⟨k, rfl⟩ := hm
  have h0 := L.pow.ne_zero _ _ h
  exact ⟨L.pow.int_defined _ k (right_ne_zero_of_mul h0), L.pow.int_defined _ k (left_ne_zero_of_mul h0), by
    rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, mul_zpow]⟩

/-- A power of a power with an integer exponent `m`, times another power. -/
theorem InterpretationLaws.pow_pow_mul_pow_of_integer_exponent (L : InterpretationLaws I P) {u p m r e : 𝕜} (hm : ∃ k : ℤ, m = k) (hp : P.powDefined u p)
    (hr : P.powDefined u r) (he : e = m * p + r) :
    P.powDefined u e ∧ P.pow u e = P.pow (P.pow u p) m * P.pow u r := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨h1, h2⟩ := L.alg.mul_int _ _ k hp
  obtain ⟨h3, h4⟩ := L.alg.add _ _ _ h1 hr
  rw [he, mul_comm]
  exact ⟨h3, by rw [h4, h2, L.pow.pow_int]⟩

theorem InterpretationLaws.pow_zero_exponent (L : InterpretationLaws I P) {u : 𝕜} (h : u ≠ 0) : P.powDefined u 0 ∧ P.pow u 0 = 1 := by
  constructor
  · simpa using L.pow.int_defined u 0 h
  · simpa using L.pow.pow_int u 0

theorem InterpretationLaws.pow_one_exponent (L : InterpretationLaws I P) {u : 𝕜} (h : u ≠ 0) : P.powDefined u 1 ∧ P.pow u 1 = u :=
  ⟨by simpa using L.pow.int_defined u 1 h, L.pow.pow_one u⟩

theorem InterpretationLaws.pow_succ_exponent (L : InterpretationLaws I P) {u p : 𝕜} (h : P.powDefined u p) :
    P.powDefined u (p + 1) ∧ P.pow u (p + 1) = P.pow u p * u :=
  ⟨by simpa using L.pow.shift_defined _ _ 1 h, by simpa using L.pow.pow_add_int u p 1 (L.pow.ne_zero _ _ h)⟩

theorem InterpretationLaws.pow_pred_exponent (L : InterpretationLaws I P) {u p : 𝕜} (h : P.powDefined u p) :
    P.pow u (p + -1) = P.pow u p * u⁻¹ := by
  simpa using L.pow.pow_add_int u p (-1) (L.pow.ne_zero _ _ h)

/-- A rule `∫ F dx = c (∫ H dy)[y = v(x)^A w(x)^B]` for unknown functions `v` and `w` and an `H` with values on
an open set. -/
theorem InterpretationLaws.substitution_holds_for_two_unknown_functions (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) {n : String} {cs : List Condition} {F G H g : Expr}
    (A B c : (String → 𝕜) → 𝕜)
    (hF : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x, TermIsDefined I P (Function.update env "x" x) F → ∀ v w v' w' : 𝕜,
      v = I.ext.fn "v" [x] → w = I.ext.fn "w" [x] → v' = I.ext.bind ⟨"calculus1", "diff"⟩ [fun x => I.ext.fn "v" [x]] [x] →
      w' = I.ext.bind ⟨"calculus1", "diff"⟩ [fun x => I.ext.fn "w" [x]] [x] →
      ((I.ext.fnDefined "v" [x] ∧ I.ext.bindDefined ⟨"calculus1", "diff"⟩
        [⟨fun v => I.ext.fn "v" [v], fun v => I.ext.fnDefined "v" [v]⟩] [x]) ∧
      (I.ext.fnDefined "w" [x] ∧ I.ext.bindDefined ⟨"calculus1", "diff"⟩
        [⟨fun v => I.ext.fn "w" [v], fun v => I.ext.fnDefined "w" [v]⟩] [x])) ∧
      P.powDefined v (A env) ∧ P.powDefined w (B env) ∧
      (TermIsDefined I P (Function.update env "x" x) g ∧
        exprValue I P (Function.update env "x" x) g = P.pow v (A env) * P.pow w (B env)) ∧
      TermIsDefined I P (Function.update env "x" (P.pow v (A env) * P.pow w (B env))) H ∧
      exprValue I P (Function.update env "x" x) F =
        c env * (exprValue I P (Function.update env "x" (P.pow v (A env) * P.pow w (B env))) H *
          (P.pow v (A env) * P.pow w (B env) * (A env * v' * v⁻¹ + B env * w' * w⁻¹))))
    (hH : ∀ env : String → 𝕜, ∀ w, TermIsDefined I P (Function.update env "x" w) H →
      ∀ᶠ w' in 𝓝 w, TermIsDefined I P (Function.update env "x" w') H)
    (hG : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v z,
      TermIsDefined I P (Function.update (fun k => if k = n then z else env k) "x" v) G ∧
      exprValue I P (Function.update (fun k => if k = n then z else env k) "x" v) G = c env * z) :
    SubstitutionHoldsForAllExponents I P "x" cs F G [(n, H)] [(n, g)] := by
  refine L.substitution_holds_near_point fun env hc t h => ?_
  have h1 := h.mono fun x hx => hF env hc x hx _ _ _ _ rfl rfl rfl rfl
  have k1 := (rd.near (h1.mono fun v hv => hv.1.1)).self_of_nhds
  have k2 := (rd.near (h1.mono fun v hv => hv.1.2)).self_of_nhds
  obtain ⟨-, p1, p2, e, hd, hv⟩ := h1.self_of_nhds
  have s1 := L.pow_pred_exponent p1
  have s2 := L.pow_pred_exponent p2
  have hy := (L.hasDerivAt_pow_comp k1 (.inr p1)).fun_mul (L.hasDerivAt_pow_comp k2 (.inr p2))
  refine ⟨fun x => exprValue I P (Function.update env "x" x) g, P.pow (I.ext.fn "v" [t]) (A env) * P.pow (I.ext.fn "w" [t]) (B env) *
      (A env * I.ext.bind ⟨"calculus1", "diff"⟩ [fun x => I.ext.fn "v" [x]] [t] * (I.ext.fn "v" [t])⁻¹ +
        B env * I.ext.bind ⟨"calculus1", "diff"⟩ [fun x => I.ext.fn "w" [x]] [t] * (I.ext.fn "w" [t])⁻¹), c env,
    (hy.congr_deriv ?_).congr_of_eventuallyEq (h1.mono fun x hx => hx.2.2.2.1.2),
    h1.mono fun x hx => hx.2.2.2.1.1, fun _ => rfl, ?_, ?_, .of_forall fun x Φ => ?_⟩
  · rw [s1, s2]
    ring
  · simp only [e.2]
    exact hH env _ hd
  · simp only [e.2]
    exact hv
  · have e : (fun k => if k ∈ [n] then Φ k (exprValue I P (Function.update env "x" x) g) else env k) =
        fun k => if k = n then Φ n (exprValue I P (Function.update env "x" x) g) else env k := by
      funext k
      by_cases hk : k = n <;> simp [hk]
    rw [e]
    exact hG env hc x _

end OSR.Toolkit
