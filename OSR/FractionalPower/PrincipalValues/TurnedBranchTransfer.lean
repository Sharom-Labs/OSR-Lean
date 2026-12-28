module

public import OSR.FractionalPower.PrincipalValues.CoveredCuts
import OSR.FractionalPower.PrincipalValues.VaryingPowers

@[expose] public section

/-!
# Principal values from a proof for every branch

If a formula holds for the branches whose cut is turned by a small angle, then it holds with principal values
(`holdsOnDomain_of_turned`).  The angle depends on the values of the parameters and on the point: it is so small that no
constant base lies between the two cuts, and no varying one near the point.  There both branches have the same
values, so the derivative is the same.

The logarithm is turned with the powers, since `a ^ p` has the derivative `a ^ p * ln a` in `p`.  A
varying argument of a logarithm must therefore be off the cut too, or the check fails.  The inverse functions and
the functions given by heads are not turned: they keep their own cuts and domains.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The terms of a condition can be read with the turned branch. -/
def _root_.OSR.Condition.canBeTurned : Condition → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b => a.bodiesHaveNoLogOrRoot && b.bodiesHaveNoLogOrRoot
  | .int a | .nint a | .rat a | .nrat a | .defined a => a.bodiesHaveNoLogOrRoot
  | .or c d => c.canBeTurned && d.canBeTurned
  | .pred _ _ b a => a.bodiesHaveNoLogOrRoot && b.bodiesHaveNoLogOrRoot && b.branchedParts.isEmpty

/-- The logarithms, roots, and powers in the terms of a condition. -/
def _root_.OSR.Condition.branchedParts : Condition → List Expr
  | .ne a b | .gt a b | .eq a b | .ge a b => a.branchedParts ++ b.branchedParts
  | .int a | .nint a | .rat a | .nrat a | .defined a => a.branchedParts
  | .or c d => c.branchedParts ++ d.branchedParts
  | .pred _ _ _ a => a.branchedParts

/-- The integrand `F` keeps the varying radicands of `e` off the cut. -/
def _root_.OSR.Expr.canBeTurned (x : String) (holes : List String) (e F : Expr) (ks : List Expr := []) : Bool :=
  e.bodiesHaveNoLogOrRoot && e.branchedParts.all (Expr.isCoveredBy x holes F.branchedParts ks)

/-- The rule for the integrand `F` can be read with the turned branch. -/
def _root_.OSR.Calculus.CalculusRule.canBeTurned (r : CalculusRule) (F : Expr) (ks : List Expr := []) : Bool :=
  (match r.shape with | .antideriv | .antiderivRec | .antiderivShared => true | _ => false) &&
    !r.residualIntegralHoles.contains r.x && r.conditions.all Condition.canBeTurned &&
    F.canBeTurned r.x r.residualIntegralHoles F ks && r.result.canBeTurned r.x r.residualIntegralHoles F ks &&
    r.integrals.all fun i => i.2.canBeTurned r.x r.residualIntegralHoles F ks

section

variable {E : HeadInterpretation ℂ} {x : String} {holes : List String} {env : String → ℂ} {t : ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

/-! ## Small angles -/

theorem eventually_offTurnedCut (u : ℂ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), OffTurnedCut δ u := by
  have : (0 : ℝ) < u.arg + Real.pi := by linarith [Complex.neg_pi_lt_arg u]
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds this)] with δ h
  exact .inr (by linarith)

/-- A base off the cut is off the turned cuts too, near the point, for every small angle. -/
theorem eventually_offTurnedCut_of_mem_slitPlane {f : ℂ → ℂ} (hf : ContinuousAt f t) (h : f t ∈ Complex.slitPlane) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t, OffTurnedCut δ (f v) := by
  have : (0 : ℝ) < (f t).arg + Real.pi := by linarith [Complex.neg_pi_lt_arg (f t)]
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds this)] with δ hδ
  have hc : ContinuousAt (fun v => (f v).arg) t := (Complex.continuousAt_arg h).comp hf
  exact (hc.eventually (eventually_gt_nhds (show δ - Real.pi < (f t).arg by linarith))).mono fun _ => .inr

/-! ## Bases -/

/-- The assignment `ρ v` gives the bound variable the value `v` and changes only the holes. -/
def ChangesOnlyHoles (env : String → ℂ) (x : String) (holes : List String) (ρ : ℂ → String → ℂ) : Prop :=
  ∀ v n, n ∉ holes → ρ v n = Function.update env x v n

theorem eval_eq_of_changesOnlyHoles {ρ : ℂ → String → ℂ} (hρ : ChangesOnlyHoles env x holes ρ) {a : Expr}
    (h : a.variesWith holes = false) (v : ℂ) :
    evalWithPowers J Q (ρ v) a = evalWithPowers J Q (Function.update env x v) a :=
  (evalWithPowers_and_definedWithPowers_congr J Q a fun n hn => hρ v n fun hh => by
    simp only [Expr.variesWith, List.any_eq_false] at h
    exact h n hn (by simpa using hh)).1.1

theorem eval_eq_of_not_variesWith {ρ : ℂ → String → ℂ} (hρ : ChangesOnlyHoles env x holes ρ) {a : Expr}
    (h : a.variesWith (x :: holes) = false) (v : ℂ) : evalWithPowers J Q (ρ v) a = evalWithPowers J Q env a := by
  have hn : ∀ n ∈ a.varList, n ≠ x ∧ n ∉ holes := fun n hn => by
    simp only [Expr.variesWith, List.any_eq_false] at h
    simpa using h n hn
  exact (evalWithPowers_and_definedWithPowers_congr J Q a fun n h =>
    (hρ v n (hn n h).2).trans (Function.update_of_ne (hn n h).1 _ _)).1.1

theorem mem_varList_of_variesWith {a : Expr} (h : a.variesWith (x :: holes) = true) (h' : a.variesWith holes = false) :
    x ∈ a.varList := by
  obtain ⟨n, hn, h⟩ := List.any_eq_true.1 h
  simp only [Expr.variesWith, List.any_eq_false] at h'
  have h2 := h' n hn
  simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
  exact (h.resolve_right h2) ▸ hn

variable {F : Expr} {ks : List Expr}

/-- Wherever the exponents of `x` in `F` are integers, `ks` are. -/
def IntegersFollow (E : HeadInterpretation ℂ) (x : String) (holes : List String) (F : Expr) (ks : List Expr) (env : String → ℂ) : Prop :=
  (∀ e ∈ (Expr.var x).exponentsIn (x :: holes) F.branchedParts, ∃ k : ℤ, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e = k) →
    ∀ e ∈ ks, ∃ k : ℤ, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e = k

/-- A radicand of the integrand is off the cut at `t`, or 0 all around it. -/
theorem mem_slitPlane_or_eventually_eq_zero_of_isRadicandIn
    (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complexRoots (x :: holes) (Function.update env x v) F) {a : Expr}
    (ha : a.isAnalyticIn x = true) (hv : a.variesWith (x :: holes) = true) (h : a.isRadicandIn F.branchedParts = true) :
    AnalyticAt ℂ (fun v => evalWithPowers J Q (Function.update env x v) a) t ∧
      (evalWithPowers J Q (Function.update env x t) a ∈ Complex.slitPlane ∨
        ∀ᶠ v in 𝓝 t, evalWithPowers J Q (Function.update env x v) a = 0) := by
  obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
  have hQ := hF.mono fun v hd => (hasValueOffCuts_of_mem_branchedParts F hq).1 hd
  suffices hs : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complexRoots (x :: holes) (Function.update env x v) a ∧
      (evalWithPowers J Q (Function.update env x v) a ∈ Complex.slitPlane ∨
        evalWithPowers J Q (Function.update env x v) a = 0) by
    have hA := analyticAt_of_hasValueOffCuts E (List.mem_cons_self ..) env t a ha (hs.mono fun _ h => hasValueOffCuts_of_complexRoots h.1)
    exact ⟨hA, mem_slitPlane_or_eventually_eq_zero hA (hs.mono fun _ h => h.2)⟩
  refine hQ.mono fun v hd => ?_
  split at h
  · obtain rfl := of_decide_eq_true h
    simp only [HasValueOffCuts, hv] at hd
    exact ⟨hd.1, hd.2.2.2⟩
  · rename_i b p
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hp⟩ := h
    have hn := not_integer_of_isNonIntegerFraction (E := E) (ρ := Function.update env x v) hp
    simp only [HasValueOffCuts, hv] at hd
    refine ⟨hd.1, hd.2.2.elim (fun h => ?_) fun h => .inl (h.resolve_right fun h => hn h.2)⟩
    obtain ⟨-, n, h, -⟩ := h
    exact absurd ⟨n, (FieldInterpretation.toInt?_eq _ _ _).1 h⟩ hn
  · cases h

/-- The exponents of `a` in the integrand are integers, or the powers of `a` keep it off the cut. -/
theorem integer_exponents_or_off
    (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complexRoots (x :: holes) (Function.update env x v) F) {a : Expr}
    (hv : a.variesWith (x :: holes) = true) (ha : a.isAnalyticIn x = true) :
    (∀ e ∈ a.exponentsIn (x :: holes) F.branchedParts, ∃ k : ℤ, evalWithPowers J Q env e = k) ∨
      AnalyticAt ℂ (fun v => evalWithPowers J Q (Function.update env x v) a) t ∧
      (evalWithPowers J Q (Function.update env x t) a ∈ Complex.slitPlane ∨
        ∀ᶠ v in 𝓝 t, evalWithPowers J Q (Function.update env x v) a = 0) := by
  by_cases hall : ∀ e ∈ a.exponentsIn (x :: holes) F.branchedParts, ∃ k : ℤ, evalWithPowers J Q env e = k
  · exact .inl hall
  · refine .inr ?_
    push Not at hall
    obtain ⟨e, he, hn⟩ := hall
    obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.1 he
    clear he
    split at hqe
    · rename_i b p'
      split at hqe
      · rename_i hb
        obtain ⟨rfl, hpv⟩ := hb
        obtain rfl := Option.some.inj hqe
        have hs : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complexRoots (x :: holes) (Function.update env x v) b ∧
            evalWithPowers J Q (Function.update env x v) b ∈ Complex.slitPlane := hF.mono fun v hd => by
          have hd := (hasValueOffCuts_of_mem_branchedParts F hq).1 hd
          have hc : evalWithPowers J Q (Function.update env x v) p' = evalWithPowers J Q env p' :=
            eval_eq_of_not_variesWith (holes := holes) (ρ := fun v => Function.update env x v) (fun _ _ _ => rfl) hpv v
          simp only [HasValueOffCuts, hv, hc] at hd
          refine ⟨hd.1, hd.2.2.elim (fun h => ?_) fun h => h.resolve_right fun h => ?_⟩
          · obtain ⟨-, n, h, -⟩ := h
            exact absurd ((FieldInterpretation.toInt?_eq _ _ _).1 h) (hn n)
          · exact h.2.elim fun k hk => hn k hk
        exact ⟨analyticAt_of_hasValueOffCuts E (List.mem_cons_self ..) env t b ha (hs.mono fun _ h => hasValueOffCuts_of_complexRoots h.1), .inl hs.self_of_nhds.2⟩
      · cases hqe
    · cases hqe

theorem integersFollow_nil : IntegersFollow E x holes F [] env := fun _ _ h => by cases h

/-- The exponent `p` is an integer, or the powers of `a` in the integrand keep `a` off the cut. -/
theorem integer_or_off_of_isIntegerIf
    (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complexRoots (x :: holes) (Function.update env x v) F) {a p : Expr}
    (hv : a.variesWith (x :: holes) = true) (ha : a.isAnalyticIn x = true)
    (hks : IntegersFollow E x holes F ks env)
    (hi : p.isIntegerIf (a.exponentsIn (x :: holes) F.branchedParts ++ if a = .var x then ks else []) = true) :
    (∃ k : ℤ, evalWithPowers J Q env p = k) ∨ AnalyticAt ℂ (fun v => evalWithPowers J Q (Function.update env x v) a) t ∧
      (evalWithPowers J Q (Function.update env x t) a ∈ Complex.slitPlane ∨
        ∀ᶠ v in 𝓝 t, evalWithPowers J Q (Function.update env x v) a = 0) :=
  (integer_exponents_or_off hF hv ha).imp_left fun h => integer_of_isIntegerIf (fun e he => (List.mem_append.1 he).elim (h e) fun hm => by
    by_cases hx : a = .var x
    · rw [if_pos hx] at hm
      subst hx
      exact hks h e hm
    · rw [if_neg hx] at hm
      cases hm) p hi

/-- What the check of a logarithm, root, or power gives. -/
theorem eventually_is_off {ρ : ℂ → String → ℂ} (hρ : ChangesOnlyHoles env x holes ρ)
    (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complexRoots (x :: holes) (Function.update env x v) F) {q : Expr}
    (hks : IntegersFollow E x holes F ks env) (hq : q.isCoveredBy x holes F.branchedParts ks = true) :
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t, IsOffTurnedCut E δ (ρ v) q) ∧
      ∀ᶠ v in 𝓝 t, IsOffPrincipalCut J Q (x :: holes) (ρ v) q := by
  have const : ∀ a : Expr, a.variesWith (x :: holes) = false →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t, OffTurnedCut δ (evalWithPowers J Q (ρ v) a) := fun a h => by
    simp only [eval_eq_of_not_variesWith hρ h]
    exact (eventually_offTurnedCut _).mono fun _ h => .of_forall fun _ => h
  have slit : ∀ a : Expr, a.variesWith holes = false →
      AnalyticAt ℂ (fun v => evalWithPowers J Q (Function.update env x v) a) t →
      (evalWithPowers J Q (Function.update env x t) a ∈ Complex.slitPlane ∨
        ∀ᶠ v in 𝓝 t, evalWithPowers J Q (Function.update env x v) a = 0) →
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t, OffTurnedCut δ (evalWithPowers J Q (ρ v) a)) ∧
        ∀ᶠ v in 𝓝 t, evalWithPowers J Q (ρ v) a ∈ Complex.slitPlane ∨ evalWithPowers J Q (ρ v) a = 0 := fun a hh hA h => by
    simp only [eval_eq_of_changesOnlyHoles hρ hh]
    rcases h with h | h
    · exact ⟨eventually_offTurnedCut_of_mem_slitPlane hA.continuousAt h,
        (hA.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds h)).mono fun _ => .inl⟩
    · exact ⟨.of_forall fun _ => h.mono fun _ => .inl, h.mono fun _ => .inr⟩
  have rad : ∀ a : Expr, a.variesWith (x :: holes) = true → a.isAnalyticIn x = true → a.variesWith holes = false →
      a.isRadicandIn F.branchedParts = true → _ := fun a hv ha hh h =>
    have := mem_slitPlane_or_eventually_eq_zero_of_isRadicandIn hF ha hv h
    slit a hh this.1 this.2
  have base : ∀ a : Expr, (!a.variesWith (x :: holes) ||
      (a.isAnalyticIn x && !a.variesWith holes && a.isRadicandIn F.branchedParts)) = true →
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t, OffTurnedCut δ (evalWithPowers J Q (ρ v) a)) ∧
        ∀ᶠ v in 𝓝 t, a.variesWith (x :: holes) = false ∨
          evalWithPowers J Q (ρ v) a ∈ Complex.slitPlane ∨ evalWithPowers J Q (ρ v) a = 0 := fun a h => by
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at h
    cases hv : a.variesWith (x :: holes) with
    | false => exact ⟨const a hv, .of_forall fun _ => .inl rfl⟩
    | true =>
      obtain ⟨⟨ha, hh⟩, h⟩ := h.resolve_left (by simp [hv])
      exact ⟨(rad a hv ha hh h).1, (rad a hv ha hh h).2.mono fun _ => .inr⟩
  unfold Expr.isCoveredBy at hq
  split at hq
  · exact ⟨(base _ hq).1, .of_forall fun _ => trivial⟩
  · exact base _ hq
  · rename_i a p
    cases hv : a.variesWith (x :: holes) with
    | false =>
      exact ⟨(const a hv).mono fun _ h => h.mono fun _ => .inl, .of_forall fun _ => .inl hv⟩
    | true =>
      simp only [hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hq
      obtain ⟨⟨ha, hh⟩, hq⟩ := hq
      have fin : _ → _ := fun h : (∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t, OffTurnedCut δ (evalWithPowers J Q (ρ v) a)) ∧
          ∀ᶠ v in 𝓝 t, evalWithPowers J Q (ρ v) a ∈ Complex.slitPlane ∨ evalWithPowers J Q (ρ v) a = 0 =>
        show (∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t, IsOffTurnedCut E δ (ρ v) (.pow a p)) ∧
          ∀ᶠ v in 𝓝 t, IsOffPrincipalCut J Q (x :: holes) (ρ v) (.pow a p) from
        ⟨h.1.mono fun _ h => h.mono fun _ => .inl, h.2.mono fun _ h => .inr (.inl h)⟩
      rcases hq with hq | ⟨hp, hi⟩
      · exact fin (rad a hv ha hh hq)
      · rcases integer_or_off_of_isIntegerIf hF hv ha hks hi with hk | h
        · have h : ∀ v, ∃ k : ℤ, evalWithPowers J Q (ρ v) p = k := fun v => by
            rw [eval_eq_of_not_variesWith hρ hp]
            exact hk
          exact ⟨.of_forall fun _ => .of_forall fun v => .inr (h v), .of_forall fun v => .inr (.inr (h v))⟩
        · exact fin (slit a hh h.1 h.2)
  · rename_i h1 h2 h3
    constructor
    · refine .of_forall fun δ => .of_forall fun v => ?_
      unfold IsOffTurnedCut
      split
      · exact absurd rfl (h1 _)
      · exact absurd rfl (h2 _ _)
      · exact absurd rfl (h3 _ _)
      · trivial
    · refine .of_forall fun v => ?_
      unfold IsOffPrincipalCut
      split
      · exact absurd rfl (h2 _ _)
      · exact absurd rfl (h3 _ _)
      · trivial

/-- For every small angle, the turned branch gives `e` its principal value near `t`, on the same domain, and `e` has a value
off the cuts where it has one. -/
theorem eventually_turned_eq {ρ : ℂ → String → ℂ} (hρ : ChangesOnlyHoles env x holes ρ)
    (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complexRoots (x :: holes) (Function.update env x v) F) {e : Expr}
    (hks : IntegersFollow E x holes F ks env) (he : e.canBeTurned x holes F ks = true) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t,
      evalWithPowers _ (PowerExtension.turned E δ) (ρ v) e = evalWithPowers J Q (ρ v) e ∧
      (DefinedWithPowers _ (PowerExtension.turned E δ) (ρ v) e ↔ HasValueOffCuts J Q .complexRoots (x :: holes) (ρ v) e) := by
  obtain ⟨hb, hc⟩ := Bool.and_eq_true_iff.1 he
  rw [List.all_eq_true] at hc
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t, ∀ q ∈ e.branchedParts, IsOffTurnedCut E δ (ρ v) q := by
    refine ((Set.Finite.eventually_all (List.finite_toSet e.branchedParts)).2 fun q hq =>
      (eventually_is_off hρ hF hks (hc q hq)).1).mono fun δ h => ?_
    exact (Set.Finite.eventually_all (List.finite_toSet e.branchedParts)).2 h
  have h2 : ∀ᶠ v in 𝓝 t, ∀ q ∈ e.branchedParts, IsOffPrincipalCut J Q (x :: holes) (ρ v) q :=
    (Set.Finite.eventually_all (List.finite_toSet e.branchedParts)).2 fun q hq => (eventually_is_off hρ hF hks (hc q hq)).2
  filter_upwards [h1, self_mem_nhdsWithin] with δ h1 h0
  filter_upwards [h1, h2] with v h1 h2
  obtain ⟨a, b, -⟩ := turned_value_and_domain h0 (ρ v) e hb h1
  exact ⟨a, b.trans ⟨(hasValueOffCuts_of_isOffPrincipalCut e h2).1,
    fun h => ((hasValueOffCuts_iff (PrincipalValueLaws.complexRootsWithHeads E)).1 h).1⟩⟩

theorem bodies_turned {δ : ℝ} (h0 : 0 < δ) (ρ : String → ℂ) (y : String) : ∀ b : Expr, b.bodiesHaveNoLogOrRoot = true →
    b.branchedParts = [] →
    evalBodiesAsFunctionsWithPowers _ (PowerExtension.turned E δ) ρ y b = evalBodiesAsFunctionsWithPowers J Q ρ y b ∧
      (DefinedSomewhereWithPowers _ (PowerExtension.turned E δ) ρ y b ↔ DefinedSomewhereWithPowers J Q ρ y b)
  | .cons b bs, hb, hp => by
    obtain ⟨hb1, hb2⟩ := Bool.and_eq_true_iff.1 hb
    obtain ⟨hp1, hp2⟩ := List.append_eq_nil_iff.1 hp
    obtain ⟨i1, i2⟩ := bodies_turned h0 ρ y bs hb2 hp2
    have hc : ∀ σ : String → ℂ, evalWithPowers _ (PowerExtension.turned E δ) σ b = evalWithPowers J Q σ b ∧
        (DefinedWithPowers _ (PowerExtension.turned E δ) σ b ↔ DefinedWithPowers J Q σ b) := fun σ => by
      obtain ⟨h1, h2, -⟩ := turned_value_and_domain (E := E) h0 σ b hb1 (by simp [hp1])
      exact ⟨h1, h2.trans ⟨fun h => (definedWithPowers_of_branchedParts_eq_nil b hp1).1 h,
        hasValueOffCuts_of_definedWithPowers (PrincipalValueLaws.complexRootsWithHeads E) _⟩⟩
    simp only [evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, i1, i2, fun σ => (hc σ).1, fun σ => (hc σ).2, and_self]
  | .var _, _, _ | .int _, _, _ | .const _, _, _ | .app1 _ _, _, _ | .app2 _ _ _, _, _ | .pow _ _, _, _ | .nil, _, _
  | .head _ _, _, _ | .fn _ _, _, _ | .bind _ _ _ _, _, _ => by
    simp only [evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, and_self]

/-- A condition that holds with principal values holds for the turned branch. -/
theorem conditionHoldsWithPowers_turned {δ : ℝ} (h0 : 0 < δ) : ∀ {c : Condition}, c.canBeTurned = true →
    (∀ q ∈ c.branchedParts, IsOffTurnedCut E δ env q) → ConditionHoldsWithPrincipalValues J Q .complexRoots env c →
      ConditionHoldsWithPowers _ (PowerExtension.turned E δ) env c
  | .or _ _, hc, hq, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
    exact h.imp (conditionHoldsWithPowers_turned h0 h1 fun q h => hq q (List.mem_append_left _ h))
      (conditionHoldsWithPowers_turned h0 h2 fun q h => hq q (List.mem_append_right _ h))
  | .ne a b, hc, hq, h | .gt a b, hc, hq, h | .eq a b, hc, hq, h | .ge a b, hc, hq, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
    obtain ⟨a1, a2, -⟩ := turned_value_and_domain h0 env a h1 fun q h => hq q (List.mem_append_left _ h)
    obtain ⟨b1, b2, -⟩ := turned_value_and_domain h0 env b h2 fun q h => hq q (List.mem_append_right _ h)
    simp only [ConditionHoldsWithPowers, a1, a2, b1, b2]
    exact h
  | .int a, hc, hq, h | .nint a, hc, hq, h | .rat a, hc, hq, h | .nrat a, hc, hq, h | .defined a, hc, hq, h => by
    obtain ⟨a1, a2, -⟩ := turned_value_and_domain h0 env a hc hq
    simp only [ConditionHoldsWithPowers, a1, a2]
    exact h
  | .pred s y b a, hc, hq, h => by
    simp only [Condition.canBeTurned, Bool.and_eq_true, List.isEmpty_iff] at hc
    obtain ⟨-, -, a3, a4⟩ := turned_value_and_domain h0 env a hc.1.1 hq
    obtain ⟨b1, b2⟩ := bodies_turned (E := E) h0 env y b hc.1.2 hc.2
    obtain ⟨c1, c2⟩ := evalBodiesOffCuts_eq (I := J) (P := Q) (V := .complexRoots) (env := env) (env' := env) (x := y) (b := b)
      fun e he _ => ⟨rfl, (definedWithPowers_of_branchedParts_eq_nil e (branchedParts_eq_nil_of_mem_elements hc.2 he)).1,
        hasValueOffCuts_of_definedWithPowers (PrincipalValueLaws.complexRootsWithHeads E) _⟩
    simp only [ConditionHoldsWithPrincipalValues, c1, c2] at h
    simp only [ConditionHoldsWithPowers, a3, a4, b1, b2]
    exact h

theorem eventually_conditions_turned {cs : List Condition} (hc : cs.all Condition.canBeTurned = true)
    (h : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues J Q .complexRoots env c) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c ∈ cs, ConditionHoldsWithPowers _ (PowerExtension.turned E δ) env c := by
  have key : ∀ q : Expr, ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsOffTurnedCut E δ env q := fun q => by
    unfold IsOffTurnedCut
    split
    · exact eventually_offTurnedCut _
    · exact eventually_offTurnedCut _
    · exact (eventually_offTurnedCut _).mono fun _ => .inl
    · exact .of_forall fun _ => trivial
  have hall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c ∈ cs, ∀ q ∈ c.branchedParts, IsOffTurnedCut E δ env q :=
    (Set.Finite.eventually_all (List.finite_toSet cs)).2 fun c _ =>
      (Set.Finite.eventually_all (List.finite_toSet c.branchedParts)).2 fun q _ => key q
  filter_upwards [hall, self_mem_nhdsWithin] with δ hall h0 c hm
  exact conditionHoldsWithPowers_turned h0 (List.all_eq_true.1 hc c hm) (hall c hm) (h c hm)

/-- **Principal values from a proof for the turned branches.** -/
theorem holdsOnDomain_of_turned {r : CalculusRule} {F : Expr} {ks : List Expr} (hr : r.canBeTurned F ks = true)
    (hks : ∀ env, (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues J Q .complexRoots env c) → IntegersFollow E r.x r.residualIntegralHoles F ks env)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 → r.HoldsForIntegrandWithPowers _ (PowerExtension.turned E δ) F) :
    r.HoldsOnDomain J Q (HasValueOffCuts J Q .complexRoots r.varyingVariables)
      (ConditionHoldsWithPrincipalValues J Q .complexRoots) F := by
  simp only [CalculusRule.canBeTurned, Bool.and_eq_true, Bool.not_eq_true'] at hr
  obtain ⟨⟨⟨⟨⟨hs, hx⟩, hc⟩, hbF⟩, hbG⟩, hbI⟩ := hr
  have hx : r.x ∉ r.residualIntegralHoles := by simpa using hx
  have hbI : ∀ i ∈ r.integrals, i.2.canBeTurned r.x r.residualIntegralHoles F ks = true := List.all_eq_true.1 hbI
  have small : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds one_pos)] with δ h1 h2
    exact ⟨h1, h2⟩
  have hu : ∀ env : String → ℂ, ChangesOnlyHoles env r.x r.residualIntegralHoles fun v => Function.update env r.x v :=
    fun _ _ _ _ => rfl
  have ha : ∀ (env : String → ℂ) (Φ : String → ℂ → ℂ), ChangesOnlyHoles env r.x r.residualIntegralHoles
      fun v => assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v := fun env Φ v n hn => by
    change Function.update (fun n => if n ∈ r.integrals.map (·.1) then Φ n v else env n) r.x v n = _
    by_cases hnx : n = r.x
    · rw [hnx, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hnx, Function.update_of_ne hnx]
      exact ite_eq_right hn
  unfold CalculusRule.HoldsOnDomain
  unfold CalculusRule.HoldsForIntegrandWithPowers at h
  split at hs
  · rename_i hsh
    simp only [hsh] at h ⊢
    intro env hC t hF
    obtain ⟨δ, ⟨h0, h1⟩, hC', hF', hG'⟩ := (small.and ((eventually_conditions_turned hc hC).and
      ((eventually_turned_eq (hu env) hF (hks env hC) hbF).and (eventually_turned_eq (hu env) hF (hks env hC) hbG)))).exists
    obtain ⟨hd, hD⟩ := h δ h0 h1 env hC' t (by filter_upwards [hF, hF'] with v h h' using h'.2.2 h)
    refine ⟨by filter_upwards [hd, hG'] with v h h' using h'.2.1 h, ?_⟩
    rw [hF'.self_of_nhds.1] at hD
    exact hD.congr_of_eventuallyEq (hG'.mono fun _ h => h.1.symm)
  · rename_i hsh
    simp only [hsh] at h ⊢
    intro env hC t hF
    have hI : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ r.integrals, ∀ᶠ v in 𝓝 t,
        evalWithPowers _ (PowerExtension.turned E δ) (Function.update env r.x v) i.2 = evalWithPowers J Q (Function.update env r.x v) i.2 ∧
        (DefinedWithPowers _ (PowerExtension.turned E δ) (Function.update env r.x v) i.2 ↔
          HasValueOffCuts J Q .complexRoots (r.x :: r.residualIntegralHoles) (Function.update env r.x v) i.2) :=
      (Set.Finite.eventually_all (List.finite_toSet r.integrals)).2 fun i hi => eventually_turned_eq (hu env) hF (hks env hC) (hbI i hi)
    refine ⟨?_, fun Φ hΦ => ?_⟩
    · obtain ⟨δ, ⟨h0, h1⟩, hC', hF', hI'⟩ := (small.and ((eventually_conditions_turned hc hC).and
        ((eventually_turned_eq (hu env) hF (hks env hC) hbF).and hI))).exists
      obtain ⟨hd, -⟩ := h δ h0 h1 env hC' t (by filter_upwards [hF, hF'] with v h h' using h'.2.2 h)
      intro i hi
      filter_upwards [hd i hi, hI' i hi] with v h h' using h'.2.1 h
    · obtain ⟨δ, ⟨h0, h1⟩, hC', hF', hI', hG'⟩ := (small.and ((eventually_conditions_turned hc hC).and
        ((eventually_turned_eq (hu env) hF (hks env hC) hbF).and (hI.and (eventually_turned_eq (ha env Φ) hF (hks env hC) hbG))))).exists
      obtain ⟨-, hd⟩ := h δ h0 h1 env hC' t (by filter_upwards [hF, hF'] with v h h' using h'.2.2 h)
      obtain ⟨hd, hD⟩ := hd Φ fun i hi => by rw [(hI' i hi).self_of_nhds.1]; exact hΦ i hi
      refine ⟨by filter_upwards [hd, hG'] with v h h' using h'.2.1 h, ?_⟩
      rw [hF'.self_of_nhds.1] at hD
      exact hD.congr_of_eventuallyEq (hG'.mono fun _ h => h.1.symm)
  · rename_i hsh
    simp only [hsh] at h ⊢
    intro env hC t hF Φ hΦ
    have hI := (Set.Finite.eventually_all (List.finite_toSet r.integrals)).2 fun i hi =>
      eventually_turned_eq (ha env Φ) hF (hks env hC) (hbI i hi)
    obtain ⟨δ, ⟨h0, h1⟩, hC', hF', hI', hG'⟩ := (small.and ((eventually_conditions_turned hc hC).and
      ((eventually_turned_eq (hu env) hF (hks env hC) hbF).and (hI.and (eventually_turned_eq (ha env Φ) hF (hks env hC) hbG))))).exists
    obtain ⟨hi, hd, hD⟩ := h δ h0 h1 env hC' t (by filter_upwards [hF, hF'] with v h h' using h'.2.2 h) Φ
      fun i hi => by rw [(hI' i hi).self_of_nhds.1]; exact hΦ i hi
    refine ⟨fun i hm => by filter_upwards [hi i hm, hI' i hm] with v h h' using h'.2.1 h,
      by filter_upwards [hd, hG'] with v h h' using h'.2.1 h, ?_⟩
    rw [hF'.self_of_nhds.1] at hD
    exact hD.congr_of_eventuallyEq (hG'.mono fun _ h => h.1.symm)
  · cases hs

end

end OSR.FractionalPower
