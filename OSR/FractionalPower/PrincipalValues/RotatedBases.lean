module

public import OSR.FractionalPower.PrincipalValues.KnownConstants
public import OSR.FractionalPower.PrincipalValues.RotatedAssignments
public import OSR.FractionalPower.PrincipalValues.RotatedValues
public import OSR.FractionalPower.PrincipalValues.TurnedBranchTransfer

@[expose] public section

/-!
# The bases for rotated parameters

For every small angle the rotated base of a root or power is off its cut: a constant base because its weight is positive, a varying
one because the integrand keeps it off the cut, near the point.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The base of `q` varies with `x`, and the integrand keeps it off the cut because of what the conditions `cs` say about the exponents:
one of its powers in the integrand has an exponent that is not an integer, unless the exponent of `q` is an integer. -/
def _root_.OSR.Expr.isCoveredIn (cs : List Condition) (x : String) (holes : List String) (parts : List Expr) : Expr → Bool
  | .app2 .root a _ => a.isAnalyticIn x && !a.variesWith holes &&
      (nonIntegersIn cs).any (Expr.isIntegerIf (a.exponentsIn (x :: holes) parts ++ integersIn cs))
  | .pow a p => a.isAnalyticIn x && !a.variesWith holes &&
      ((nonIntegersIn cs).any (Expr.isIntegerIf (a.exponentsIn (x :: holes) parts ++ integersIn cs)) ||
        (!p.variesWith (x :: holes) && p.isIntegerIf (a.exponentsIn (x :: holes) parts ++ integersIn cs)))
  | _ => false

/-- The base `a` of the root or power `q` has an integer weight and moves off the cut; with `strict := false` it may also stay.
`cs` are the conditions, and `parts` are the roots and powers of the integrand. -/
def _root_.OSR.Expr.baseMovesOff (strict : Bool) (cs : List Condition) (x : String) (holes ex : List String) (ω : List (String × Weight))
    (parts : List Expr) (q a : Expr) : Bool :=
  match a.integerWeight? (x :: holes) ex ω with
  | none => false
  | some n => (decide (n = 0) && (!strict || q.isOneOf parts && a.variesWith (x :: holes))) ||
      (if a.variesWith (x :: holes) then q.isCoveredBy x holes parts || q.isCoveredIn cs x holes parts
        else decide (0 < n) || a.isKnownOffCut cs)

/-- The exponent is an integer, by its form or by a condition. -/
def _root_.OSR.Expr.isIntegerExponent (cs : List Condition) (varying : List String) (p : Expr) : Bool :=
  p.signedIntegerLiteral?.isSome || (!p.variesWith varying && p.isIntegerIf (integersIn cs))

/-- `Expr.baseMovesOff` for the base of `q`, unless the exponent is an integer. -/
def _root_.OSR.Expr.movesOff (strict : Bool) (cs : List Condition) (x : String) (holes ex : List String) (ω : List (String × Weight))
    (parts : List Expr) : Expr → Bool
  | .app2 .root a b => (Expr.app2 .root a b).baseMovesOff strict cs x holes ex ω parts a
  | .pow a p => ((a.exponentialBase? ω).isSome && !a.variesWith (x :: holes)) || p.isIntegerExponent cs (x :: holes) || (Expr.pow a p).baseMovesOff strict cs x holes ex ω parts a
  | _ => true

section

variable {E : HeadInterpretation ℂ} {ρ : String → ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

theorem eventually_rotatesOffCut_of_pos {n : ℤ} (hn : 0 < n) (u : ℂ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), RotatesOffCut δ n u := by
  have h : Tendsto (fun δ : ℝ => u.arg - δ * n) (𝓝 0) (𝓝 u.arg) := by
    have : Continuous fun δ : ℝ => u.arg - δ * n := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [nhdsWithin_le_nhds (h.eventually (eventually_gt_nhds (Complex.neg_pi_lt_arg u))), self_mem_nhdsWithin] with δ h1 h2
  have : 0 < δ * n := mul_pos h2 (by exact_mod_cast hn)
  exact .inr ⟨h1, by linarith [Complex.arg_le_pi u]⟩

theorem eventually_rotatesOffCut_of_mem_slitPlane (n : ℤ) {f : ℂ → ℂ} {t : ℂ} (hf : ContinuousAt f t) (h : f t ∈ Complex.slitPlane) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t, RotatesOffCut δ n (f v) := by
  have hc : ContinuousAt (fun p : ℝ × ℂ => (f p.2).arg - p.1 * n) (0, t) := by
    have h1 : ContinuousAt (fun p : ℝ × ℂ => (f p.2).arg) (0, t) :=
      ContinuousAt.comp (g := fun v => (f v).arg) (f := Prod.snd) (x := ((0 : ℝ), t)) ((Complex.continuousAt_arg h).comp hf) continuousAt_snd
    exact h1.sub (continuousAt_fst.mul continuousAt_const)
  have h1 : (f t).arg - (0 : ℝ) * n ∈ Set.Ioo (-Real.pi) Real.pi := by
    rw [zero_mul, sub_zero]
    exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 h).1⟩
  have h2 := hc.eventually (isOpen_Ioo.mem_nhds h1)
  rw [nhds_prod_eq] at h2
  exact nhdsWithin_le_nhds (h2.curry.mono fun _ h => h.mono fun _ h => .inr h)

variable {env : String → ℂ} {x : String} {holes ex : List String} {ω : List (String × Weight)} {t : ℂ} {F : Expr}

theorem rotates_off_of_isOneOf {q a : Expr} {δ : ℝ} {n : ℤ} {v : ℂ} (hn : n = 0) (hv : a.variesWith (x :: holes) = true)
    (hd : HasValueOffCuts J Q .complexRoots (x :: holes) (Function.update env x v) F) (hq : q ∈ F.branchedParts) :
    (∀ b, q = .app2 .root a b → RotatesOffCut δ n (evalWithPowers J Q (Function.update env x v) a)) ∧
    ∀ p, q = .pow a p → (∃ k : ℤ, evalWithPowers J Q (Function.update env x v) p = k) ∨
      RotatesOffCut δ n (evalWithPowers J Q (Function.update env x v) a) := by
  have hd := (hasValueOffCuts_of_mem_branchedParts F hq).1 hd
  have slit : ∀ {u : ℂ}, u ∈ Complex.slitPlane → RotatesOffCut δ n u := fun {u} h => .inr (by
    subst hn
    rw [Int.cast_zero, mul_zero, sub_zero]
    exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.mem_slitPlane_iff_arg.1 h).1⟩)
  constructor
  · rintro b rfl
    simp only [HasValueOffCuts, hv] at hd
    exact hd.2.2.2.elim slit .inl
  · rintro p rfl
    simp only [HasValueOffCuts, hv] at hd
    rcases hd.2.2 with ⟨-, k, hk, -⟩ | h | h
    · exact .inl ⟨k, (FieldInterpretation.toInt?_eq _ _ _).1 hk⟩
    · exact .inr (slit h)
    · exact .inl h.2

theorem exists_integer_of_isIntegerExponent {cs : List Condition} (hC : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues J Q .complexRoots env c)
    {V : List String} {p : Expr} (h : p.isIntegerExponent cs V = true) : ∃ k : ℤ, evalWithPowers J Q env p = k := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    exact ⟨k, eval_of_signedIntegerLiteral? hk⟩
  · exact integer_of_isIntegerIf (integer_of_mem_integersIn hC) p (Bool.and_eq_true_iff.1 h).2

theorem exists_integer_of_changesOnlyHoles {cs : List Condition} (hC : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues J Q .complexRoots env c)
    {ρ : ℂ → String → ℂ} (hρ : ChangesOnlyHoles env x holes ρ) {p : Expr} (h : p.isIntegerExponent cs (x :: holes) = true) (v : ℂ) :
    ∃ k : ℤ, evalWithPowers J Q (ρ v) p = k := by
  rcases Bool.or_eq_true_iff.1 h with h' | h'
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h'
    exact ⟨k, eval_of_signedIntegerLiteral? hk⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h'
    rw [eval_eq_of_not_variesWith hρ h'.1]
    exact exists_integer_of_isIntegerExponent hC h

/-- What `Expr.isCoveredIn` gives: the exponent is an integer, or the base is off the cut near the point. -/
theorem integer_or_off_of_isCoveredIn {cs : List Condition} (hC : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues J Q .complexRoots env c)
    (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complexRoots (x :: holes) (Function.update env x v) F) {a : Expr}
    (hv : a.variesWith (x :: holes) = true) (ha : a.isAnalyticIn x = true) :
    ((nonIntegersIn cs).any (Expr.isIntegerIf (a.exponentsIn (x :: holes) F.branchedParts ++ integersIn cs)) = true →
      AnalyticAt ℂ (fun v => evalWithPowers J Q (Function.update env x v) a) t ∧
        (evalWithPowers J Q (Function.update env x t) a ∈ Complex.slitPlane ∨
          ∀ᶠ v in 𝓝 t, evalWithPowers J Q (Function.update env x v) a = 0)) ∧
    ∀ p : Expr, p.isIntegerIf (a.exponentsIn (x :: holes) F.branchedParts ++ integersIn cs) = true →
      (∃ k : ℤ, evalWithPowers J Q env p = k) ∨ AnalyticAt ℂ (fun v => evalWithPowers J Q (Function.update env x v) a) t ∧
        (evalWithPowers J Q (Function.update env x t) a ∈ Complex.slitPlane ∨
          ∀ᶠ v in 𝓝 t, evalWithPowers J Q (Function.update env x v) a = 0) := by
  have key : ∀ p : Expr, p.isIntegerIf (a.exponentsIn (x :: holes) F.branchedParts ++ integersIn cs) = true → _ := fun p hp =>
    (integer_exponents_or_off hF hv ha).imp_left fun h => integer_of_isIntegerIf
      (fun e he => (List.mem_append.1 he).elim (h e) (integer_of_mem_integersIn hC e)) p hp
  refine ⟨fun h => ?_, key⟩
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 h
  exact (key e h).resolve_left (not_integer_of_mem_nonIntegersIn hC e he)

/-- What the check of a root or power gives, for the assignments `ρ v`. -/
theorem eventually_rotates_off {strict : Bool} {cs : List Condition} (hC : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues J Q .complexRoots env c)
    {ρ : ℂ → String → ℂ} (hρ : ChangesOnlyHoles env x holes ρ)
    (hstrict : strict = true → ρ = fun v => Function.update env x v)
    (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complexRoots (x :: holes) (Function.update env x v) F) {q : Expr}
    (hq : q.movesOff strict cs x holes ex ω F.branchedParts = true) :
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t, RotatesOff E strict δ (x :: holes) ex ω (ρ v) q) ∧
      ∀ᶠ v in 𝓝 t, IsOffOrStays E (x :: holes) ex ω (ρ v) q := by
  have const : ∀ (a : Expr) (n : ℤ), a.variesWith (x :: holes) = false → (decide (0 < n) || a.isKnownOffCut cs) = true →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t, RotatesOffCut δ n (evalWithPowers J Q (ρ v) a) := fun a n hv h => by
    simp only [eval_eq_of_not_variesWith hρ hv]
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact (eventually_rotatesOffCut_of_pos (of_decide_eq_true h) _).mono fun _ h => .of_forall fun _ => h
    · rcases eq_zero_or_mem_slitPlane_of_isKnownOffCut hC h with h | h
      · exact .of_forall fun _ => .of_forall fun _ => .inl h
      · exact eventually_rotatesOffCut_of_mem_slitPlane n continuousAt_const h
  have varying : ∀ (a : Expr) (n : ℤ), a.variesWith holes = false →
      AnalyticAt ℂ (fun v => evalWithPowers J Q (Function.update env x v) a) t ∧
      (evalWithPowers J Q (Function.update env x t) a ∈ Complex.slitPlane ∨
        ∀ᶠ v in 𝓝 t, evalWithPowers J Q (Function.update env x v) a = 0) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t, RotatesOffCut δ n (evalWithPowers J Q (ρ v) a) := fun a n hh h => by
    simp only [eval_eq_of_changesOnlyHoles hρ hh]
    rcases h.2 with h0 | h0
    · exact eventually_rotatesOffCut_of_mem_slitPlane n h.1.continuousAt h0
    · exact .of_forall fun _ => h0.mono fun _ => .inl
  have offcut : ∀ a : Expr, a.variesWith holes = false →
      AnalyticAt ℂ (fun v => evalWithPowers J Q (Function.update env x v) a) t ∧
      (evalWithPowers J Q (Function.update env x t) a ∈ Complex.slitPlane ∨
        ∀ᶠ v in 𝓝 t, evalWithPowers J Q (Function.update env x v) a = 0) →
      ∀ᶠ v in 𝓝 t, evalWithPowers J Q (ρ v) a ∈ Complex.slitPlane ∨ evalWithPowers J Q (ρ v) a = 0 := fun a hh h => by
    simp only [eval_eq_of_changesOnlyHoles hρ hh]
    rcases h.2 with h0 | h0
    · exact (h.1.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds h0)).mono fun _ => .inl
    · exact h0.mono fun _ => .inr
  unfold Expr.movesOff at hq
  split at hq
  · rename_i a b
    unfold Expr.baseMovesOff at hq
    split at hq
    · cases hq
    · rename_i n hn
      have huniq : ∀ {m}, a.integerWeight? (x :: holes) ex ω = some m → m = n := fun h => Option.some.inj (h.symm.trans hn)
      rcases Bool.or_eq_true_iff.1 hq with h | h
      · obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 h
        obtain rfl := of_decide_eq_true h0
        refine ⟨?_, .of_forall fun _ => .inl hn⟩
        cases strict with
        | false => exact .of_forall fun _ => .of_forall fun _ m hm => .inl ⟨rfl, huniq hm⟩
        | true =>
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (by simpa using h : _ = true)
          rw [hstrict rfl]
          exact .of_forall fun _ => hF.mono fun _ hd m hm =>
            .inr (huniq hm ▸ (rotates_off_of_isOneOf rfl h2 hd (mem_of_isOneOf h1)).1 _ rfl)
      · split at h
        · rename_i hv
          rcases Bool.or_eq_true_iff.1 h with h | h
          case inr =>
            simp only [Expr.isCoveredIn, Bool.and_eq_true, Bool.not_eq_true'] at h
            have h' := (integer_or_off_of_isCoveredIn hC hF hv h.1.1).1 h.2
            refine ⟨(varying a n h.1.2 h').mono fun _ h => h.mono fun _ h m hm => .inr (huniq hm ▸ h), ?_⟩
            exact (offcut a h.1.2 h').mono fun _ h => .inr (.inr h)
          refine ⟨?_, (eventually_is_off hρ hF integersFollow_nil h).2.mono fun _ => .inr⟩
          simp only [Expr.isCoveredBy, ite_self, List.append_nil, hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
          exact (varying a n h.1.2 (mem_slitPlane_or_eventually_eq_zero_of_isRadicandIn hF h.1.1 hv h.2)).mono
            fun _ h => h.mono fun _ h m hm => .inr (huniq hm ▸ h)
        · rename_i hv
          simp only [Bool.not_eq_true] at hv
          exact ⟨(const a n hv h).mono fun _ h => h.mono fun _ h m hm => .inr (huniq hm ▸ h), .of_forall fun _ => .inr (.inl hv)⟩
  · rename_i a p
    rcases Bool.or_eq_true_iff.1 hq with hk | hq
    · rcases Bool.or_eq_true_iff.1 hk with hk | hk
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
        obtain ⟨k, hb⟩ := Option.isSome_iff_exists.1 hk.1
        exact ⟨.of_forall fun _ => .of_forall fun _ => .inr fun m hm => by simp [Expr.integerWeight?, weight?_of_exponentialBase? hb] at hm,
          .of_forall fun _ => .inr (.inl hk.2)⟩
      have hk := exists_integer_of_changesOnlyHoles hC hρ hk
      exact ⟨.of_forall fun _ => .of_forall fun v => .inl (hk v), .of_forall fun v => .inr (.inr (.inr (hk v)))⟩
    unfold Expr.baseMovesOff at hq
    split at hq
    · cases hq
    · rename_i n hn
      have huniq : ∀ {m}, a.integerWeight? (x :: holes) ex ω = some m → m = n := fun h => Option.some.inj (h.symm.trans hn)
      rcases Bool.or_eq_true_iff.1 hq with h | h
      · obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 h
        obtain rfl := of_decide_eq_true h0
        refine ⟨?_, .of_forall fun _ => .inl hn⟩
        cases strict with
        | false => exact .of_forall fun _ => .of_forall fun _ => .inr fun m hm => .inl ⟨rfl, huniq hm⟩
        | true =>
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (by simpa using h : _ = true)
          rw [hstrict rfl]
          exact .of_forall fun _ => hF.mono fun _ hd =>
            ((rotates_off_of_isOneOf (n := 0) rfl h2 hd (mem_of_isOneOf h1)).2 _ rfl).imp id fun h m hm => .inr (huniq hm ▸ h)
      · split at h
        · rename_i hv
          rcases Bool.or_eq_true_iff.1 h with h | h
          case inr =>
            simp only [Expr.isCoveredIn, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
            obtain ⟨⟨ha, hh⟩, h⟩ := h
            have hoff : (∃ k : ℤ, evalWithPowers J Q env p = k ∧ p.variesWith (x :: holes) = false) ∨
                AnalyticAt ℂ (fun v => evalWithPowers J Q (Function.update env x v) a) t ∧
                  (evalWithPowers J Q (Function.update env x t) a ∈ Complex.slitPlane ∨
                    ∀ᶠ v in 𝓝 t, evalWithPowers J Q (Function.update env x v) a = 0) := by
              rcases h with h | ⟨hp, h⟩
              · exact .inr ((integer_or_off_of_isCoveredIn hC hF hv ha).1 h)
              · exact ((integer_or_off_of_isCoveredIn hC hF hv ha).2 p h).imp_left fun ⟨k, hk⟩ => ⟨k, hk, hp⟩
            rcases hoff with ⟨k, hk, hp⟩ | h'
            · have hk : ∀ v, ∃ k : ℤ, evalWithPowers J Q (ρ v) p = k := fun v => ⟨k, by rw [eval_eq_of_not_variesWith hρ hp]; exact hk⟩
              exact ⟨.of_forall fun _ => .of_forall fun v => .inl (hk v), .of_forall fun v => .inr (.inr (.inr (hk v)))⟩
            · refine ⟨(varying a n hh h').mono fun _ h => h.mono fun _ h => .inr fun m hm => .inr (huniq hm ▸ h), ?_⟩
              exact (offcut a hh h').mono fun _ h => .inr (.inr (.inl h))
          refine ⟨?_, (eventually_is_off hρ hF integersFollow_nil h).2.mono fun _ => .inr⟩
          simp only [Expr.isCoveredBy, ite_self, List.append_nil, hv, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
          obtain ⟨⟨ha, hh⟩, h⟩ := h
          have fin := fun h => (varying a n hh h).mono fun _ h => h.mono fun v h =>
            show RotatesOff E strict _ (x :: holes) ex ω (ρ v) (.pow a p) from .inr fun m hm => .inr (huniq hm ▸ h)
          rcases h with h | ⟨hp, h⟩
          · exact fin (mem_slitPlane_or_eventually_eq_zero_of_isRadicandIn hF ha hv h)
          · rcases integer_or_off_of_isIntegerIf (ks := []) hF hv ha integersFollow_nil (by simpa only [ite_self, List.append_nil] using h) with ⟨k, hk⟩ | h
            · exact .of_forall fun _ => .of_forall fun v => .inl ⟨k, by rw [eval_eq_of_not_variesWith hρ hp]; exact hk⟩
            · exact fin h
        · rename_i hv
          simp only [Bool.not_eq_true] at hv
          exact ⟨(const a n hv h).mono fun _ h => h.mono fun _ h => .inr fun m hm => .inr (huniq hm ▸ h),
            .of_forall fun _ => .inr (.inl hv)⟩
  · rename_i h1 h2
    refine ⟨.of_forall fun _ => .of_forall fun _ => ?_, .of_forall fun _ => .inr ?_⟩
    · unfold RotatesOff
      split
      · exact absurd rfl (h1 _ _)
      · exact absurd rfl (h2 _ _)
      · trivial
    · unfold IsOffPrincipalCut
      split
      · exact absurd rfl (h1 _ _)
      · exact absurd rfl (h2 _ _)
      · trivial

end

end OSR.FractionalPower
