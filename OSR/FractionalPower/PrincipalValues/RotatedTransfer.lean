module

public import OSR.FractionalPower.PrincipalValues.RotatedBases

@[expose] public section

/-!
# A rule with principal values, from its old statement for rotated parameters

`holdsOnDomain_of_rotated` needs no proof of the rule, only the old statement: at the assignment `env` the new statement is the old one at
the rotated assignment, for one small angle.  So it does not matter which laws the old proof uses, or which functions the rule has.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The base of a root or power without a variable has a positive integer weight, or it is a positive number. -/
def _root_.OSR.Expr.constantBaseMovesOff (ex : List String) (ω : List (String × Weight)) : Expr → Bool
  | .app2 .root a _ => match a.integerWeight? [] ex ω with
    | none => false
    | some n => decide (0 < n) || a.isPositiveNumber
  | .pow a p => p.integerLiteral?.isSome || match a.integerWeight? [] ex ω with
    | none => false
    | some n => decide (0 < n) || a.isPositiveNumber
  | _ => true

/-- The weights are the same. -/
def Weight.eq (u v : Weight) : Bool := decide (Weight.addMul u (-1) v = [])

/-- The condition says the same for rotated parameters. -/
def _root_.OSR.Condition.hasWeight (ex : List String) (ω : List (String × Weight)) : Condition → Bool
  | .or c d => c.hasWeight ex ω && d.hasWeight ex ω
  | .ne a b | .eq a b => match a.weight? [] ex ω, b.weight? [] ex ω with
    | some u, some v => a.isZeroTerm || b.isZeroTerm || Weight.eq u v
    | _, _ => false
  | .gt a b | .ge a b => decide (a.weight? [] ex ω = some []) && decide (b.weight? [] ex ω = some [])
  | .int a | .nint a | .rat a | .nrat a => decide (a.weight? [] ex ω = some [])
  | .defined a => (a.weight? [] ex ω).isSome
  | .pred _ y b a => decide (a.weight? [] ex ω = some []) && b.varList.all fun s => decide (weightOf ω s = [])

/-- `e` has the weight `w`, and its roots and powers move off their cuts. -/
def _root_.OSR.Expr.canBeRotated (strict : Bool) (x : String) (holes ex : List String) (ω : List (String × Weight)) (parts : List Expr)
    (w : Weight) (e : Expr) : Bool :=
  (match e.weight? (x :: holes) ex ω with
    | some u => Weight.eq u w
    | none => false) && e.branchedParts.all (Expr.movesOff strict x holes ex ω parts)

/-- The new statement follows from the old one by rotating the parameters; `wF` is the weight of the integrand. -/
def _root_.OSR.Calculus.CalculusRule.canBeRotated (r : CalculusRule) (ex : List String) (ω : List (String × Weight)) (wF : Weight)
    (F : Expr) : Bool :=
  (match r.shape with
    | .antideriv | .antiderivRec => true
    | _ => false) && !r.residualIntegralHoles.contains r.x &&
  ex.all (fun s => decide (weightOf ω s = []) && !(r.x :: r.residualIntegralHoles).contains s) &&
  r.conditions.all (fun c => c.hasWeight ex ω && c.branchedParts.all (Expr.constantBaseMovesOff ex ω)) &&
  F.canBeRotated true r.x r.residualIntegralHoles ex ω F.branchedParts wF &&
  r.result.canBeRotated false r.x r.residualIntegralHoles ex ω F.branchedParts (Weight.addMul wF 1 (weightOf ω r.x)) &&
  r.integrals.all fun i => match i.2.weight? (r.x :: r.residualIntegralHoles) ex ω with
    | some w => i.2.canBeRotated false r.x r.residualIntegralHoles ex ω F.branchedParts w &&
        Weight.eq (Weight.addMul w 1 (weightOf ω r.x)) (weightOf ω i.1)
    | none => false

theorem Weight.val_eq_of_eq {u v : Weight} (h : Weight.eq u v = true) (σ : String → ℂ) : u.val σ = v.val σ := by
  have h1 := Weight.val_addMul σ u v (-1)
  rw [of_decide_eq_true h] at h1
  simp only [Weight.val] at h1; push_cast at h1; linear_combination -h1

section

variable {E : HeadInterpretation ℂ} {env : String → ℂ} {x : String} {holes ex : List String} {ω : List (String × Weight)} {t : ℂ}
  {F : Expr} {δ : ℝ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

theorem rotatesOff_of_strict {V : List String} {ρ : String → ℂ} {q : Expr} (h : RotatesOff E true δ V ex ω ρ q) :
    RotatesOff E false δ V ex ω ρ q := by
  unfold RotatesOff at h ⊢
  split at h
  · exact fun n hn => .inr ((h n hn).resolve_left (by simp))
  · exact h.imp id fun h n hn => .inr ((h n hn).resolve_left (by simp))
  · trivial

/-! ## Conditions -/

theorem conditionHoldsWithPowers_rotated (hex : ∀ s ∈ ex, weightOf ω s = []) : ∀ {c : Condition}, c.hasWeight ex ω = true →
    (∀ q ∈ c.branchedParts, RotatesOff E true δ [] ex ω env q) → ConditionHoldsWithPrincipalValues J Q .complex env c →
      ConditionHoldsWithPowers J Q (rotateParameters δ ω env env) c := by
  have key : ∀ {a : Expr} {w : Weight}, a.weight? [] ex ω = some w → (∀ q ∈ a.branchedParts, RotatesOff E true δ [] ex ω env q) →
      evalWithPowers J Q (rotateParameters δ ω env env) a = evalWithPowers J Q env a * rotation δ (w.val env) ∧
      evalArgumentsWithPowers J Q (rotateParameters δ ω env env) a = evalArgumentsWithPowers J Q env a ∧
      (HasValueOffCuts J Q .complex [] env a → DefinedWithPowers J Q (rotateParameters δ ω env env) a) ∧
      (ArgumentsHaveValuesOffCuts J Q .complex [] env a → DefinedArgumentsWithPowers J Q (rotateParameters δ ω env env) a) := fun hw hq => by
    obtain ⟨h1, h2, h3, -⟩ := rotated_value_and_domain (E := E) hex (fun _ _ => rfl) _ hw fun q h => rotatesOff_of_strict (hq q h)
    exact ⟨h1, h2, h3 hq⟩
  have hr0 : ∀ z : ℂ, z * rotation δ (Weight.val env []) = z := fun z => by simp [Weight.val, rotation_zero]
  intro c
  induction c with
  | or c d ihc ihd =>
    intro hc hq h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
    exact h.imp (ihc h1 fun q h => hq q (List.mem_append_left _ h)) (ihd h2 fun q h => hq q (List.mem_append_right _ h))
  | ne a b | eq a b =>
    intro hc hq h
    unfold Condition.hasWeight at hc
    split at hc
    · rename_i u v hu hv
      obtain ⟨a1, -, a3, -⟩ := key hu fun q h => hq q (List.mem_append_left _ h)
      obtain ⟨b1, -, b3, -⟩ := key hv fun q h => hq q (List.mem_append_right _ h)
      refine ⟨a3 h.1, b3 h.2.1, ?_⟩
      have h := h.2.2
      rw [a1, b1]
      rcases Bool.or_eq_true_iff.1 hc with hc | hc
      · rcases Bool.or_eq_true_iff.1 hc with hc | hc <;>
        simp only [eval_of_isZeroTerm hc, zero_mul, ne_eq, zero_eq_mul, mul_eq_zero, rotation_ne_zero, or_false] at h ⊢ <;>
        first | exact h | exact fun h' => h h'.symm | exact h.symm
      · rw [Weight.val_eq_of_eq hc]
        first | rw [h] | exact fun h' => h (mul_right_cancel₀ (rotation_ne_zero _ _) h')
    · cases hc
  | gt a b | ge a b =>
    intro hc hq h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
    obtain ⟨a1, -, a3, -⟩ := key (of_decide_eq_true h1) fun q h => hq q (List.mem_append_left _ h)
    obtain ⟨b1, -, b3, -⟩ := key (of_decide_eq_true h2) fun q h => hq q (List.mem_append_right _ h)
    rw [hr0] at a1 b1
    refine ⟨a3 h.1, b3 h.2.1, ?_⟩
    rw [a1, b1]; exact h.2.2
  | int a | nint a | rat a | nrat a =>
    intro hc hq h
    obtain ⟨a1, -, a3, -⟩ := key (of_decide_eq_true hc) hq
    rw [hr0] at a1
    refine ⟨a3 h.1, ?_⟩
    rw [a1]; exact h.2
  | defined a =>
    intro hc hq h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hc
    exact (key hw hq).2.2.1 h
  | pred s y b a =>
    intro hc hq h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hc
    obtain ⟨-, a2, -, a4⟩ := key (of_decide_eq_true h1) hq
    have hb : ∀ n ∈ b.varList, rotateParameters δ ω env env n = env n := fun n hn => by
      simp only [rotateParameters, of_decide_eq_true (List.all_eq_true.1 h2 n hn), hr0]
    have bodies : ∀ b : Expr, (∀ n ∈ b.varList, rotateParameters δ ω env env n = env n) →
        evalBodiesAsFunctionsWithPowers J Q (rotateParameters δ ω env env) y b = evalBodiesAsFunctionsWithPowers J Q env y b ∧
        (DefinedSomewhereWithPowers J Q (rotateParameters δ ω env env) y b ↔ DefinedSomewhereWithPowers J Q env y b) := by
      intro b
      induction b with
      | cons b bs _ ih =>
        intro hb
        obtain ⟨i1, i2⟩ := ih fun n hn => hb n (List.mem_append_right _ hn)
        have hc : ∀ v, _ := fun v => evalWithPowers_and_definedWithPowers_congr J Q b
          (ρ := Function.update (rotateParameters δ ω env env) y v) (ρ' := Function.update env y v) fun n hn => by
            by_cases h : n = y
            · subst h; simp
            · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hb n (List.mem_append_left _ hn)
        simp only [evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, i1, i2, fun v => (hc v).1.1, fun v => (hc v).2.1, and_self]
      | _ => intro _; exact ⟨rfl, Iff.rfl⟩
    obtain ⟨b1, b2⟩ := bodies b hb
    exact ⟨a4 h.1, b2.2 h.2.1, by rw [b1, a2]; exact h.2.2⟩

theorem eventually_conditions_rotated (hex : ∀ s ∈ ex, weightOf ω s = []) {cs : List Condition}
    (hcs : (cs.all fun c => c.hasWeight ex ω && c.branchedParts.all (Expr.constantBaseMovesOff ex ω)) = true)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues J Q .complex env c) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c ∈ cs, ConditionHoldsWithPowers J Q (rotateParameters δ ω env env) c := by
  have base : ∀ (a : Expr) (n : ℤ), (decide (0 < n) || a.isPositiveNumber) = true →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), RotatesOffCut δ n (evalWithPowers J Q env a) := fun a n h => by
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact eventually_rotatesOffCut_of_pos (of_decide_eq_true h) _
    · obtain ⟨r, hr, e⟩ := exists_pos_of_isPositiveNumber (E := E) (ρ := env) h
      rw [e]
      exact (eventually_rotatesOffCut_of_mem_slitPlane n (t := 0) (f := fun _ => (r : ℂ)) continuousAt_const
        (Complex.ofReal_mem_slitPlane.2 hr)).mono fun _ h => h.self_of_nhds
  have part : ∀ q : Expr, q.constantBaseMovesOff ex ω = true → ∀ᶠ δ in 𝓝[>] (0 : ℝ), RotatesOff E true δ [] ex ω env q := fun q hq => by
    unfold Expr.constantBaseMovesOff at hq
    split at hq
    · split at hq
      · cases hq
      · rename_i n hn
        exact (base _ n hq).mono fun δ h m hm => .inr (by rw [Option.some.inj (hm.symm.trans hn)]; exact h)
    · rcases Bool.or_eq_true_iff.1 hq with hk | hq
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
        exact .of_forall fun _ => .inl ⟨k, eval_of_integerLiteral? hk⟩
      · split at hq
        · cases hq
        · rename_i n hn
          exact (base _ n hq).mono fun δ h => .inr fun m hm => .inr (by rw [Option.some.inj (hm.symm.trans hn)]; exact h)
    · rename_i h1 h2
      refine .of_forall fun _ => ?_
      unfold RotatesOff
      split
      · exact absurd rfl (h1 _ _)
      · exact absurd rfl (h2 _ _)
      · trivial
  rw [List.all_eq_true] at hcs
  have hall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c ∈ cs, ∀ q ∈ c.branchedParts, RotatesOff E true δ [] ex ω env q :=
    (Set.Finite.eventually_all (List.finite_toSet cs)).2 fun c hm =>
      (Set.Finite.eventually_all (List.finite_toSet c.branchedParts)).2 fun q hq =>
        part q (List.all_eq_true.1 (Bool.and_eq_true_iff.1 (hcs c hm)).2 q hq)
  exact hall.mono fun δ h c hm => conditionHoldsWithPowers_rotated hex (Bool.and_eq_true_iff.1 (hcs c hm)).1 (h c hm) (hc c hm)

/-! ## Expressions -/

/-- The value for rotated parameters near `t`, for every small angle. -/
theorem eventually_rotated_eq {strict : Bool} {ρ : ℂ → String → ℂ} (hρ : ChangesOnlyHoles env x holes ρ)
    (hstrict : strict = true → ρ = fun v => Function.update env x v)
    (hex : ∀ s ∈ ex, weightOf ω s = [] ∧ s ≠ x ∧ s ∉ holes)
    (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complex (x :: holes) (Function.update env x v) F) {e : Expr} {w : Weight}
    (he : e.canBeRotated strict x holes ex ω F.branchedParts w = true) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t,
      evalWithPowers J Q (rotateParameters δ ω env (ρ v)) e = evalWithPowers J Q (ρ v) e * rotation δ (w.val env) ∧
      (strict = true → HasValueOffCuts J Q .complex (x :: holes) (ρ v) e → DefinedWithPowers J Q (rotateParameters δ ω env (ρ v)) e) ∧
      (DefinedWithPowers J Q (rotateParameters δ ω env (ρ v)) e → HasValueOffCuts J Q .complex (x :: holes) (ρ v) e) := by
  obtain ⟨hw, hq⟩ := Bool.and_eq_true_iff.1 he
  split at hw
  · rename_i u hu
    rw [List.all_eq_true] at hq
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t, ∀ q ∈ e.branchedParts, RotatesOff E strict δ (x :: holes) ex ω (ρ v) q := by
      refine ((Set.Finite.eventually_all (List.finite_toSet e.branchedParts)).2 fun q hm =>
        (eventually_rotates_off hρ hstrict hF (hq q hm)).1).mono fun δ h => ?_
      exact (Set.Finite.eventually_all (List.finite_toSet e.branchedParts)).2 h
    have h2 : ∀ᶠ v in 𝓝 t, ∀ q ∈ e.branchedParts, IsOffOrStays E (x :: holes) ex ω (ρ v) q :=
      (Set.Finite.eventually_all (List.finite_toSet e.branchedParts)).2 fun q hm => (eventually_rotates_off hρ hstrict hF (hq q hm)).2
    filter_upwards [h1] with δ h1
    filter_upwards [h1, h2] with v h1 h2
    have h1' : ∀ q ∈ e.branchedParts, RotatesOff E false δ (x :: holes) ex ω (ρ v) q := fun q hm => by
      cases strict
      · exact h1 q hm
      · exact rotatesOff_of_strict (h1 q hm)
    obtain ⟨a, -, b, c⟩ := rotated_value_and_domain (σ := env) (fun s hs => (hex s hs).1)
      (fun s hs => (hρ v s (hex s hs).2.2).trans (Function.update_of_ne (hex s hs).2.1 _ _)) e hu h1'
    refine ⟨by rw [a, Weight.val_eq_of_eq hw], fun hs => ?_, (c h2).1⟩
    subst hs
    exact (b h1).1
  · cases hw

theorem rotateParameters_update (v : ℂ) : rotateParameters δ ω env (Function.update env x v) =
    Function.update (rotateParameters δ ω env env) x (v * rotation δ ((weightOf ω x).val env)) := by
  funext s
  by_cases h : s = x
  · subst h; simp [rotateParameters]
  · simp [rotateParameters, Function.update_of_ne h]

theorem eventually_nhds_mul_iff {r : ℂ} (hr : r ≠ 0) {p : ℂ → Prop} : (∀ᶠ u in 𝓝 (t * r), p u) ↔ ∀ᶠ v in 𝓝 t, p (v * r) := by
  have := (Homeomorph.mulRight₀ r hr).map_nhds_eq t
  change map (fun v => v * r) (𝓝 t) = 𝓝 (t * r) at this
  rw [← this, eventually_map]

/-- **Principal values from the old statement, for rotated parameters.** -/
theorem holdsOnDomain_of_rotated {r : CalculusRule} {wF : Weight} (hr : r.canBeRotated ex ω wF F = true)
    (h : r.HoldsForIntegrandWithPowers J Q F) :
    r.HoldsOnDomain J Q (HasValueOffCuts J Q .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues J Q .complex) F := by
  simp only [CalculusRule.canBeRotated, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨hs, hx⟩, hex⟩, hc⟩, hbF⟩, hbG⟩, hbI⟩ := hr
  have hx : r.x ∉ r.residualIntegralHoles := by simpa using hx
  have hex : ∀ s ∈ ex, weightOf ω s = [] ∧ s ≠ r.x ∧ s ∉ r.residualIntegralHoles := fun s hm => by
    simpa [not_or] using List.all_eq_true.1 hex s hm
  have hu : ∀ env : String → ℂ, ChangesOnlyHoles env r.x r.residualIntegralHoles fun v => Function.update env r.x v :=
    fun _ _ _ _ => rfl
  have ha : ∀ (env : String → ℂ) (Φ : String → ℂ → ℂ), ChangesOnlyHoles env r.x r.residualIntegralHoles
      fun v => assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v := fun env Φ v n hn => by
    change Function.update (fun n => if n ∈ r.integrals.map (·.1) then Φ n v else env n) r.x v n = _
    by_cases hnx : n = r.x
    · rw [hnx, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hnx, Function.update_of_ne hnx]
      exact ite_eq_right hn
  -- the derivative of the result, from the derivative for the rotated parameters
  have deriv : ∀ {δ : ℝ} {env : String → ℂ} {t f : ℂ} {G G' : ℂ → ℂ},
      (∀ᶠ v in 𝓝 t, G' (v * rotation δ ((weightOf ω r.x).val env)) =
        G v * rotation δ ((Weight.addMul wF 1 (weightOf ω r.x)).val env)) →
      HasDerivAt G' (f * rotation δ (wF.val env)) (t * rotation δ ((weightOf ω r.x).val env)) → HasDerivAt G f t :=
      fun {δ env t f G G'} hG hD => by
    have h1 := (hD.comp t ((hasDerivAt_id t).mul_const (rotation δ ((weightOf ω r.x).val env)))).mul_const
      (rotation δ ((Weight.addMul wF 1 (weightOf ω r.x)).val env))⁻¹
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq (hG.mono fun v hv => ?_)
    · rw [Weight.val_addMul, Int.cast_one, one_mul, rotation_add, one_mul, mul_assoc f]
      exact mul_inv_cancel_right₀ (mul_ne_zero (rotation_ne_zero _ _) (rotation_ne_zero _ _)) f
    · change G v = G' (v * _) * _
      rw [hv, mul_inv_cancel_right₀ (rotation_ne_zero _ _)]
  unfold CalculusRule.HoldsOnDomain
  unfold CalculusRule.HoldsForIntegrandWithPowers at h
  split at hs
  · rename_i hsh
    simp only [hsh] at h ⊢
    intro env hC t hF
    obtain ⟨δ, hC', hF', hG'⟩ := ((eventually_conditions_rotated (fun s hm => (hex s hm).1) hc hC).and
      ((eventually_rotated_eq (hu env) (fun _ => rfl) hex hF hbF).and
        (eventually_rotated_eq (hu env) (fun h => absurd h (by simp)) hex hF hbG))).exists
    simp only [rotateParameters_update] at hF' hG'
    obtain ⟨hd, hD⟩ := h _ hC' (t * rotation δ ((weightOf ω r.x).val env)) ((eventually_nhds_mul_iff (rotation_ne_zero _ _)).2
      (by filter_upwards [hF, hF'] with v h h' using h'.2.1 trivial h))
    rw [eventually_nhds_mul_iff (rotation_ne_zero _ _)] at hd
    refine ⟨by filter_upwards [hd, hG'] with v h h' using h'.2.2 h, ?_⟩
    rw [hF'.self_of_nhds.1] at hD
    exact deriv (hG'.mono fun _ h => h.1) hD
  · rename_i hsh
    simp only [hsh] at h ⊢
    intro env hC t hF
    have hbI : ∀ i ∈ r.integrals, ∃ w : Weight, i.2.canBeRotated false r.x r.residualIntegralHoles ex ω F.branchedParts w = true ∧
        w.val env + (weightOf ω r.x).val env = (weightOf ω i.1).val env := fun i hi => by
      have h := List.all_eq_true.1 hbI i hi
      split at h
      · rename_i w hw
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
        exact ⟨w, h1, by rw [← Weight.val_eq_of_eq h2, Weight.val_addMul, Int.cast_one, one_mul]⟩
      · cases h
    choose! w hw hwi using hbI
    have hI : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ r.integrals, ∀ᶠ v in 𝓝 t, _ :=
      (Set.Finite.eventually_all (List.finite_toSet r.integrals)).2 fun i hi =>
        eventually_rotated_eq (hu env) (fun h => absurd h (by simp)) hex hF (hw i hi)
    refine ⟨?_, fun Φ hΦ => ?_⟩
    · obtain ⟨δ, hC', hF', hI'⟩ := ((eventually_conditions_rotated (fun s hm => (hex s hm).1) hc hC).and
        ((eventually_rotated_eq (hu env) (fun _ => rfl) hex hF hbF).and hI)).exists
      simp only [rotateParameters_update] at hF' hI'
      obtain ⟨hd, -⟩ := h _ hC' (t * rotation δ ((weightOf ω r.x).val env)) ((eventually_nhds_mul_iff (rotation_ne_zero _ _)).2
        (by filter_upwards [hF, hF'] with v h h' using h'.2.1 trivial h))
      intro i hi
      filter_upwards [(eventually_nhds_mul_iff (rotation_ne_zero _ _)).1 (hd i hi), hI' i hi] with v h h' using h'.2.2 h
    · obtain ⟨δ, hC', hF', hI', hG'⟩ := ((eventually_conditions_rotated (fun s hm => (hex s hm).1) hc hC).and
        ((eventually_rotated_eq (hu env) (fun _ => rfl) hex hF hbF).and
          (hI.and (eventually_rotated_eq (ha env Φ) (fun h => absurd h (by simp)) hex hF hbG)))).exists
      simp only [rotateParameters_update] at hF' hI'
      obtain ⟨-, hd⟩ := h _ hC' (t * rotation δ ((weightOf ω r.x).val env)) ((eventually_nhds_mul_iff (rotation_ne_zero _ _)).2
        (by filter_upwards [hF, hF'] with v h h' using h'.2.1 trivial h))
      -- the rotated antiderivatives
      have assign : ∀ v, rotateParameters δ ω env (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) =
          assignmentWithIntegralValues (rotateParameters δ ω env env) (r.integrals.map (·.1))
            (fun n u => Φ n (u * (rotation δ ((weightOf ω r.x).val env))⁻¹) * rotation δ ((weightOf ω n).val env)) r.x
            (v * rotation δ ((weightOf ω r.x).val env)) := fun v => by
        funext s
        unfold assignmentWithIntegralValues
        by_cases h : s = r.x
        · subst h; simp [rotateParameters]
        · simp only [rotateParameters, Function.update_of_ne h, mul_inv_cancel_right₀ (rotation_ne_zero _ _)]
          split_ifs <;> rfl
      simp only [assign] at hG'
      obtain ⟨hd, hD⟩ := hd (fun n u => Φ n (u * (rotation δ ((weightOf ω r.x).val env))⁻¹) * rotation δ ((weightOf ω n).val env))
        fun i hi => by
          have hr := rotation_ne_zero δ ((weightOf ω r.x).val env)
          have h1 : HasDerivAt (fun u => Φ i.1 (u * (rotation δ ((weightOf ω r.x).val env))⁻¹))
              (evalWithPowers J Q (Function.update env r.x t) i.2 * (rotation δ ((weightOf ω r.x).val env))⁻¹)
              (t * rotation δ ((weightOf ω r.x).val env)) := by
            have h2 : HasDerivAt (Φ i.1) (evalWithPowers J Q (Function.update env r.x t) i.2)
                (t * rotation δ ((weightOf ω r.x).val env) * (rotation δ ((weightOf ω r.x).val env))⁻¹) := by
              rw [mul_inv_cancel_right₀ hr]; exact hΦ i hi
            exact (h2.comp (t * rotation δ ((weightOf ω r.x).val env))
              ((hasDerivAt_id _).mul_const (rotation δ ((weightOf ω r.x).val env))⁻¹)).congr_deriv (by rw [one_mul])
          refine (h1.mul_const (rotation δ ((weightOf ω i.1).val env))).congr_deriv ?_
          rw [(hI' i hi).self_of_nhds.1, ← hwi i hi, rotation_add]
          field_simp
      rw [eventually_nhds_mul_iff (rotation_ne_zero _ _)] at hd
      refine ⟨by filter_upwards [hd, hG'] with v h h' using h'.2.2 h, ?_⟩
      rw [hF'.self_of_nhds.1] at hD
      exact deriv (hG'.mono fun _ h => h.1) hD
  · cases hs

end

end OSR.FractionalPower
