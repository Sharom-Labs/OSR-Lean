module

public import OSR.FractionalPower.PrincipalValues.RotatedConditions

@[expose] public section

/-!
# A rule with principal values, from its old statement for rotated parameters

`holdsOnDomain_of_rotated` needs no proof of the rule, only the old statement: at the assignment `env` the new statement is the old one at
the rotated assignment, for one small angle.  So it does not matter which laws the old proof uses, or which functions the rule has.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

section

variable {E : HeadInterpretation ℂ} {env : String → ℂ} {x : String} {holes ex : List String} {ω : List (String × Weight)} {t : ℂ}
  {F : Expr} {δ : ℝ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

/-- The value for rotated parameters near `t`, for every small angle. -/
theorem eventually_rotated_eq {strict : Bool} {cs : List Condition}
    (hC : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues J Q .complexRoots env c) {ρ : ℂ → String → ℂ} (hρ : ChangesOnlyHoles env x holes ρ)
    (hstrict : strict = true → ρ = fun v => Function.update env x v)
    (hex : ∀ s ∈ ex, weightOf ω s = [] ∧ s ≠ x ∧ s ∉ holes)
    (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complexRoots (x :: holes) (Function.update env x v) F) {e : Expr} {w : Weight}
    (he : e.canBeRotated strict cs x holes ex ω F.branchedParts w = true) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t,
      evalWithPowers J Q (rotateParameters δ ω env (ρ v)) e = evalWithPowers J Q (ρ v) e * rotation δ (w.val env) ∧
      (strict = true → HasValueOffCuts J Q .complexRoots (x :: holes) (ρ v) e → DefinedWithPowers J Q (rotateParameters δ ω env (ρ v)) e) ∧
      (DefinedWithPowers J Q (rotateParameters δ ω env (ρ v)) e → HasValueOffCuts J Q .complexRoots (x :: holes) (ρ v) e) := by
  obtain ⟨he, hbase⟩ := Bool.and_eq_true_iff.1 he
  obtain ⟨hw, hq⟩ := Bool.and_eq_true_iff.1 he
  split at hw
  · rename_i u hu
    rw [List.all_eq_true] at hq
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t, ∀ q ∈ e.branchedParts, RotatesOff E strict δ (x :: holes) ex ω (ρ v) q := by
      refine ((Set.Finite.eventually_all (List.finite_toSet e.branchedParts)).2 fun q hm =>
        (eventually_rotates_off hC hρ hstrict hF (hq q hm)).1).mono fun δ h => ?_
      exact (Set.Finite.eventually_all (List.finite_toSet e.branchedParts)).2 h
    have h2 : ∀ᶠ v in 𝓝 t, ∀ q ∈ e.branchedParts, IsOffOrStays E (x :: holes) ex ω (ρ v) q :=
      (Set.Finite.eventually_all (List.finite_toSet e.branchedParts)).2 fun q hm => (eventually_rotates_off hC hρ hstrict hF (hq q hm)).2
    filter_upwards [h1, self_mem_nhdsWithin] with δ h1 hδ
    filter_upwards [h1, h2] with v h1 h2
    have h1' : ∀ q ∈ e.branchedParts, RotatesOff E false δ (x :: holes) ex ω (ρ v) q := fun q hm => by
      cases strict
      · exact h1 q hm
      · exact rotatesOff_of_strict (h1 q hm)
    obtain ⟨a, -, b, c⟩ := rotated_value_and_domain (σ := env) hδ
      (fun s hs => Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hbase s hs))
      (fun s hs => (hρ v s (hex s hs).2.2).trans (Function.update_of_ne (hex s hs).2.1 _ _)) e hu h1'
    refine ⟨by rw [a, Weight.val_eq_of_eq hw], fun hs => ?_, (c h2).1⟩
    subst hs
    exact (b h1).1
  · cases hw

theorem exponentialBase?_eq_none_of_canBeRotated {strict : Bool} {cs : List Condition} {parts : List Expr} {w : Weight} {e : Expr}
    (he : e.canBeRotated strict cs x holes ex ω parts w = true) : ∀ s ∈ x :: holes, (Expr.var s).exponentialBase? ω = none :=
  fun s hs => Option.isNone_iff_eq_none.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 he).2 s hs)

theorem rotateParameters_update (h0 : (Expr.var x).exponentialBase? ω = none) (v : ℂ) : rotateParameters δ ω env (Function.update env x v) =
    Function.update (rotateParameters δ ω env env) x (v * rotation δ ((weightOf ω x).val env)) := by
  funext s
  by_cases h : s = x
  · subst h; simp [rotateParameters, h0]
  · simp [rotateParameters, Function.update_of_ne h]

theorem eventually_nhds_mul_iff {r : ℂ} (hr : r ≠ 0) {p : ℂ → Prop} : (∀ᶠ u in 𝓝 (t * r), p u) ↔ ∀ᶠ v in 𝓝 t, p (v * r) := by
  have := (Homeomorph.mulRight₀ r hr).map_nhds_eq t
  change map (fun v => v * r) (𝓝 t) = 𝓝 (t * r) at this
  rw [← this, eventually_map]

/-- The derivative of the result, from its derivative for the rotated parameters. -/
theorem hasDerivAt_of_rotated {wF : Weight} {f : ℂ} {G G' : ℂ → ℂ}
    (hG : ∀ᶠ v in 𝓝 t, G' (v * rotation δ ((weightOf ω x).val env)) = G v * rotation δ ((Weight.addMul wF 1 (weightOf ω x)).val env))
    (hD : HasDerivAt G' (f * rotation δ (wF.val env)) (t * rotation δ ((weightOf ω x).val env))) : HasDerivAt G f t := by
  have h1 := (hD.comp t ((hasDerivAt_id t).mul_const (rotation δ ((weightOf ω x).val env)))).mul_const
    (rotation δ ((Weight.addMul wF 1 (weightOf ω x)).val env))⁻¹
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (hG.mono fun v hv => ?_)
  · rw [Weight.val_addMul, Int.cast_one, one_mul, rotation_add, one_mul, mul_assoc f]
    exact mul_inv_cancel_right₀ (mul_ne_zero (rotation_ne_zero _ _) (rotation_ne_zero _ _)) f
  · change G v = G' (v * _) * _
    rw [hv, mul_inv_cancel_right₀ (rotation_ne_zero _ _)]

/-- An antiderivative for the rotated parameters, from one for the parameters. -/
theorem hasDerivAt_rotated {Φ : ℂ → ℂ} {f a b c : ℂ} (h : HasDerivAt Φ f t) (hc : b + a = c) :
    HasDerivAt (fun u => Φ (u * (rotation δ a)⁻¹) * rotation δ c) (f * rotation δ b) (t * rotation δ a) := by
  have hr := rotation_ne_zero δ a
  have h1 : HasDerivAt (fun u => Φ (u * (rotation δ a)⁻¹)) (f * (rotation δ a)⁻¹) (t * rotation δ a) := by
    have h2 : HasDerivAt Φ f (t * rotation δ a * (rotation δ a)⁻¹) := by rwa [mul_inv_cancel_right₀ hr]
    exact (h2.comp (t * rotation δ a) ((hasDerivAt_id _).mul_const (rotation δ a)⁻¹)).congr_deriv (by rw [one_mul])
  refine (h1.mul_const (rotation δ c)).congr_deriv ?_
  rw [← hc, rotation_add]
  field_simp

/-- A residual integral for rotated parameters: the point `p` where it is read, and its integrand near that point. -/
theorem eventually_integral_rotated {cs : List Condition} (hC : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues J Q .complexRoots env c)
    {v : Weight} {i : Expr} {p : ℂ} (hex : ∀ s ∈ ex, weightOf ω s = [] ∧ s ≠ x ∧ s ∉ holes)
    (hF : ∀ᶠ v in 𝓝 p, HasValueOffCuts J Q .complexRoots (x :: holes) (Function.update env x v) F) {w : Weight}
    (hw : i.canBeRotated false cs x holes ex ((x, v) :: ω) F.branchedParts w = true) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ u in 𝓝 p,
      evalWithPowers J Q (Function.update (rotateParameters δ ω env env) x (u * rotation δ (v.val env))) i =
        evalWithPowers J Q (Function.update env x u) i * rotation δ (w.val env) ∧
      (DefinedWithPowers J Q (Function.update (rotateParameters δ ω env env) x (u * rotation δ (v.val env))) i →
        HasValueOffCuts J Q .complexRoots (x :: holes) (Function.update env x u) i) := by
  have hω : ∀ s, s ≠ x → weightOf ((x, v) :: ω) s = weightOf ω s := fun s hs => by
    simp [weightOf, List.lookup_cons, beq_eq_false_iff_ne.2 hs]
  have hωx : weightOf ((x, v) :: ω) x = v := by simp [weightOf, List.lookup_cons]
  have hρ : ∀ (δ : ℝ) (u : ℂ), rotateParameters δ ((x, v) :: ω) env (Function.update env x u) =
      Function.update (rotateParameters δ ω env env) x (u * rotation δ (v.val env)) := fun δ u => by
    funext s
    by_cases h : s = x
    · subst h; simp [rotateParameters, hωx, exponentialBase?_eq_none_of_canBeRotated hw s (.head _)]
    · simp [rotateParameters, Expr.exponentialBase?, Function.update_of_ne h, hω s h]
  have := eventually_rotated_eq hC (ρ := fun u => Function.update env x u) (fun _ _ _ => rfl) (fun h => absurd h (by simp))
    (fun s hs => ⟨(hω s (hex s hs).2.1).trans (hex s hs).1, (hex s hs).2⟩) hF hw
  simp only [hρ] at this
  exact this.mono fun _ h => h.mono fun _ h => ⟨h.1, h.2.2⟩

/-- The holes for the rotated parameters are the rotated holes. -/
theorem rotateParameters_assignment {holes' : List String} (h0 : ∀ s ∈ x :: holes', (Expr.var s).exponentialBase? ω = none) {p p' : String → ℂ → ℂ} {c : String → ℂ} (Φ : String → ℂ → ℂ) {v : ℂ}
    (hp : ∀ n ∈ holes', p' n (v * rotation δ ((weightOf ω x).val env)) = p n v * rotation δ (c n)) :
    rotateParameters δ ω env (Function.update (fun n => if n ∈ holes' then Φ n (p n v) else env n) x v) =
      Function.update (fun n => if n ∈ holes' then Φ n (p' n (v * rotation δ ((weightOf ω x).val env)) * (rotation δ (c n))⁻¹) *
        rotation δ ((weightOf ω n).val env) else rotateParameters δ ω env env n) x (v * rotation δ ((weightOf ω x).val env)) := by
  funext s
  by_cases h : s = x
  · subst h; simp [rotateParameters, h0 s (.head _)]
  · simp only [rotateParameters, Function.update_of_ne h]
    split_ifs with hs
    · rw [h0 s (.tail _ hs)]
      simp only
      rw [hp s hs, mul_inv_cancel_right₀ (rotation_ne_zero _ _)]
    · rfl

/-- The part of `holdsOnDomain_of_rotated` for rules with substitutions. -/
theorem substitution_of_rotated {r : CalculusRule} {wF : Weight} (hsh : r.shape = .antiderivSubst)
    (hex : ∀ s ∈ ex, weightOf ω s = [] ∧ s ≠ r.x ∧ s ∉ r.residualIntegralHoles)
    (hc : r.conditions.all (fun c => c.hasWeight ex ω && c.branchedParts.all (Expr.constantBaseMovesOff r.conditions ex ω)) = true)
    (hbF : F.canBeRotated true r.conditions r.x r.residualIntegralHoles ex ω F.branchedParts wF = true)
    (hbG : r.result.canBeRotated false r.conditions r.x r.residualIntegralHoles ex ω F.branchedParts (Weight.addMul wF 1 (weightOf ω r.x)) = true)
    (hbI : r.integrals.all (r.integralCanBeRotated ex ω F.branchedParts) = true)
    (h : SubstitutionHoldsForAllExponents J Q r.x r.conditions F r.result r.integrals r.substs) (env : String → ℂ)
    (hC : ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues J Q .complexRoots env c) (t : ℂ)
    (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complexRoots r.varyingVariables (Function.update env r.x v) F) :
    (∀ i ∈ r.integrals, (∀ᶠ v in 𝓝 t, ∀ g, r.substs.lookup i.1 = some g →
        HasValueOffCuts J Q .complexRoots r.varyingVariables (Function.update env r.x v) g) ∧
      ∀ᶠ u in 𝓝 (substitutedValueAtWithPowers J Q env r.substs r.x i.1 t),
        HasValueOffCuts J Q .complexRoots r.varyingVariables (Function.update env r.x u) i.2) ∧
    ∀ Φ : String → ℂ → ℂ,
      (∀ i ∈ r.integrals, HasDerivAt (Φ i.1)
        (evalWithPowers J Q (Function.update env r.x (substitutedValueAtWithPowers J Q env r.substs r.x i.1 t)) i.2)
        (substitutedValueAtWithPowers J Q env r.substs r.x i.1 t)) →
        (∀ᶠ v in 𝓝 t, HasValueOffCuts J Q .complexRoots r.varyingVariables
          (assignmentWithSubstitutedIntegralValuesWithPowers J Q env (r.integrals.map (·.1)) r.substs Φ r.x v) r.result) ∧
          HasDerivAt (fun v => evalWithPowers J Q
              (assignmentWithSubstitutedIntegralValuesWithPowers J Q env (r.integrals.map (·.1)) r.substs Φ r.x v) r.result)
            (evalWithPowers J Q (Function.update env r.x t) F) t := by
  have hu : ChangesOnlyHoles env r.x r.residualIntegralHoles fun v => Function.update env r.x v := fun _ _ _ => rfl
  have h0 := exponentialBase?_eq_none_of_canBeRotated hbF
  -- the points where the antiderivatives are read
  have hpt : ∀ i ∈ r.integrals, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ v in 𝓝 t,
      substitutedValueAtWithPowers J Q (rotateParameters δ ω env env) r.substs r.x i.1 (v * rotation δ ((weightOf ω r.x).val env)) =
        substitutedValueAtWithPowers J Q env r.substs r.x i.1 v * rotation δ ((r.pointWeight ex ω i.1).val env) ∧
      ∀ g, r.substs.lookup i.1 = some g →
        DefinedWithPowers J Q (Function.update (rotateParameters δ ω env env) r.x (v * rotation δ ((weightOf ω r.x).val env))) g →
          HasValueOffCuts J Q .complexRoots r.varyingVariables (Function.update env r.x v) g := fun i hi => by
    have h1 := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hbI i hi)).1
    simp only [CalculusRule.pointWeight, CalculusRule.substitutionOf?, hsh, substitutedValueAtWithPowers] at h1 ⊢
    cases hl : r.substs.lookup i.1 with
    | none => exact .of_forall fun _ => .of_forall fun _ => ⟨by simp, by simp⟩
    | some g =>
      simp only [hl, Option.bind_some] at h1 ⊢
      by_cases hg : g = .var r.x
      · subst hg
        exact .of_forall fun _ => .of_forall fun _ => ⟨by simp [evalWithPowers], by simp [HasValueOffCuts]⟩
      · simp only [hg, ite_false] at h1 ⊢
        have := eventually_rotated_eq hC hu (fun h => absurd h (by simp)) hex hF h1
        simp only [rotateParameters_update (h0 _ (.head _))] at this
        exact this.mono fun _ h => h.mono fun _ h => ⟨h.1, fun g' hg' => by obtain rfl := Option.some.inj hg'; exact h.2.2⟩
  -- the residual integrands near those points
  have hbI : ∀ i ∈ r.integrals, ∃ w : Weight, w.val env + (r.pointWeight ex ω i.1).val env = (weightOf ω i.1).val env ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ u in 𝓝 (substitutedValueAtWithPowers J Q env r.substs r.x i.1 t),
        evalWithPowers J Q (Function.update (rotateParameters δ ω env env) r.x (u * rotation δ ((r.pointWeight ex ω i.1).val env))) i.2 =
          evalWithPowers J Q (Function.update env r.x u) i.2 * rotation δ (w.val env) ∧
        (DefinedWithPowers J Q (Function.update (rotateParameters δ ω env env) r.x (u * rotation δ ((r.pointWeight ex ω i.1).val env))) i.2 →
          HasValueOffCuts J Q .complexRoots r.varyingVariables (Function.update env r.x u) i.2) := fun i hi => by
    have h := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 hbI i hi)).2
    split at h
    · rename_i w hw
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      refine ⟨w, by rw [← Weight.val_eq_of_eq h2, Weight.val_addMul, Int.cast_one, one_mul], ?_⟩
      cases hs : r.substitutionOf? i.1 with
      | some g =>
        rw [hs] at h1
        exact eventually_integral_rotated hC (F := .int 0) hex (.of_forall fun _ => trivial) h1
      | none =>
        rw [hs] at h1
        have ht : substitutedValueAtWithPowers J Q env r.substs r.x i.1 t = t := by
          simp only [CalculusRule.substitutionOf?, hsh] at hs
          unfold substitutedValueAtWithPowers
          cases hl : r.substs.lookup i.1 with
          | none => rfl
          | some g =>
            simp only [hl, Option.bind_some, ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at hs
            subst hs
            simp [evalWithPowers]
        rw [ht]
        exact eventually_integral_rotated hC hex hF h1
    · cases h
  choose! w hwi hw using hbI
  have hI := ((Set.Finite.eventually_all (List.finite_toSet r.integrals)).2 hpt).and
    ((Set.Finite.eventually_all (List.finite_toSet r.integrals)).2 hw)
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · obtain ⟨δ, hC', hF', hp, hI'⟩ := ((eventually_conditions_rotated hc hC).and
      ((eventually_rotated_eq hC hu (fun _ => rfl) hex hF hbF).and hI)).exists
    simp only [rotateParameters_update (h0 _ (.head _))] at hF'
    obtain ⟨hd, -⟩ := h _ hC' (t * rotation δ ((weightOf ω r.x).val env)) ((eventually_nhds_mul_iff (rotation_ne_zero _ _)).2
      (by filter_upwards [hF, hF'] with v h h' using h'.2.1 trivial h))
    intro i hi
    obtain ⟨h1, h2⟩ := hd i hi
    rw [(hp i hi).self_of_nhds.1, eventually_nhds_mul_iff (rotation_ne_zero _ _)] at h2
    rw [eventually_nhds_mul_iff (rotation_ne_zero _ _)] at h1
    exact ⟨by filter_upwards [h1, hp i hi] with v h h' using fun g hg => h'.2 g hg (h g hg),
      by filter_upwards [h2, hI' i hi] with u h h' using h'.2 h⟩
  · have ha : ChangesOnlyHoles env r.x r.residualIntegralHoles fun v =>
        assignmentWithSubstitutedIntegralValuesWithPowers J Q env (r.integrals.map (·.1)) r.substs Φ r.x v := fun v n hn => by
      unfold assignmentWithSubstitutedIntegralValuesWithPowers
      beta_reduce
      by_cases hnx : n = r.x
      · rw [hnx, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hnx, Function.update_of_ne hnx]
        exact ite_eq_right hn
    obtain ⟨δ, hC', hF', ⟨hp, hI'⟩, hG'⟩ := ((eventually_conditions_rotated hc hC).and
      ((eventually_rotated_eq hC hu (fun _ => rfl) hex hF hbF).and
        (hI.and (eventually_rotated_eq hC ha (fun h => absurd h (by simp)) hex hF hbG)))).exists
    simp only [rotateParameters_update (h0 _ (.head _))] at hF'
    obtain ⟨-, hd⟩ := h _ hC' (t * rotation δ ((weightOf ω r.x).val env)) ((eventually_nhds_mul_iff (rotation_ne_zero _ _)).2
      (by filter_upwards [hF, hF'] with v h h' using h'.2.1 trivial h))
    obtain ⟨hd, hD⟩ := hd (fun n u => Φ n (u * (rotation δ ((r.pointWeight ex ω n).val env))⁻¹) * rotation δ ((weightOf ω n).val env))
      fun i hi => by
        rw [(hp i hi).self_of_nhds.1, (hI' i hi).self_of_nhds.1]
        exact hasDerivAt_rotated (hΦ i hi) (hwi i hi)
    have hG : ∀ᶠ v in 𝓝 t, _ := hG'.and (((Set.Finite.eventually_all (List.finite_toSet r.integrals)).2 hp).mono fun v hv =>
      rotateParameters_assignment (holes' := r.integrals.map Prod.fst) h0 (x := r.x) (env := env) (ω := ω) (δ := δ) (c := fun n => (r.pointWeight ex ω n).val env)
        (p := fun n v => substitutedValueAtWithPowers J Q env r.substs r.x n v)
        (p' := fun n v => substitutedValueAtWithPowers J Q (rotateParameters δ ω env env) r.substs r.x n v) Φ (v := v)
        fun n hn => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hn
          exact (hv i hi).1)
    rw [eventually_nhds_mul_iff (rotation_ne_zero _ _)] at hd
    refine ⟨by filter_upwards [hd, hG] with v h h' using h'.1.2.2 (h'.2 ▸ h), ?_⟩
    rw [hF'.self_of_nhds.1] at hD
    exact hasDerivAt_of_rotated (hG.mono fun _ h => Eq.trans (congrArg (fun ρ => evalWithPowers J Q ρ r.result) h.2.symm) h.1.1) hD

/-- **Principal values from the old statement, for rotated parameters.** -/
theorem holdsOnDomain_of_rotated {r : CalculusRule} {wF : Weight} (hr : r.canBeRotated ex ω wF F = true)
    (h : r.HoldsForIntegrandWithPowers J Q F) :
    r.HoldsOnDomain J Q (HasValueOffCuts J Q .complexRoots r.varyingVariables) (ConditionHoldsWithPrincipalValues J Q .complexRoots) F := by
  simp only [CalculusRule.canBeRotated, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨hs, hx⟩, hex⟩, hc⟩, hbF⟩, hbG⟩, hbI⟩ := hr
  have hx : r.x ∉ r.residualIntegralHoles := by simpa using hx
  have hex : ∀ s ∈ ex, weightOf ω s = [] ∧ s ≠ r.x ∧ s ∉ r.residualIntegralHoles := fun s hm => by
    simpa [not_or] using List.all_eq_true.1 hex s hm
  have h0 := exponentialBase?_eq_none_of_canBeRotated hbF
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
    obtain ⟨δ, hC', hF', hG'⟩ := ((eventually_conditions_rotated hc hC).and
      ((eventually_rotated_eq hC (hu env) (fun _ => rfl) hex hF hbF).and
        (eventually_rotated_eq hC (hu env) (fun h => absurd h (by simp)) hex hF hbG))).exists
    simp only [rotateParameters_update (h0 _ (.head _))] at hF' hG'
    obtain ⟨hd, hD⟩ := h _ hC' (t * rotation δ ((weightOf ω r.x).val env)) ((eventually_nhds_mul_iff (rotation_ne_zero _ _)).2
      (by filter_upwards [hF, hF'] with v h h' using h'.2.1 trivial h))
    rw [eventually_nhds_mul_iff (rotation_ne_zero _ _)] at hd
    refine ⟨by filter_upwards [hd, hG'] with v h h' using h'.2.2 h, ?_⟩
    rw [hF'.self_of_nhds.1] at hD
    exact hasDerivAt_of_rotated (hG'.mono fun _ h => h.1) hD
  · rename_i hsh
    simp only [hsh] at h ⊢
    intro env hC t hF
    have hbI : ∀ i ∈ r.integrals, ∃ w : Weight, w.val env + (weightOf ω r.x).val env = (weightOf ω i.1).val env ∧
        i.2.canBeRotated false r.conditions r.x r.residualIntegralHoles ex ((r.x, weightOf ω r.x) :: ω) F.branchedParts w = true := fun i hi => by
      have hn : r.substitutionOf? i.1 = none := by simp only [CalculusRule.substitutionOf?, hsh]
      have h := List.all_eq_true.1 hbI i hi
      simp only [CalculusRule.integralCanBeRotated, CalculusRule.pointWeight, hn, Bool.true_and] at h
      split at h
      · rename_i w hw
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
        exact ⟨w, by rw [← Weight.val_eq_of_eq h2, Weight.val_addMul, Int.cast_one, one_mul], h1⟩
      · cases h
    choose! w hwi hw using hbI
    have hI : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ r.integrals, ∀ᶠ v in 𝓝 t, _ :=
      (Set.Finite.eventually_all (List.finite_toSet r.integrals)).2 fun i hi => eventually_integral_rotated hC hex hF (hw i hi)
    refine ⟨?_, fun Φ hΦ => ?_⟩
    · obtain ⟨δ, hC', hF', hI'⟩ := ((eventually_conditions_rotated hc hC).and
        ((eventually_rotated_eq hC (hu env) (fun _ => rfl) hex hF hbF).and hI)).exists
      simp only [rotateParameters_update (h0 _ (.head _))] at hF'
      obtain ⟨hd, -⟩ := h _ hC' (t * rotation δ ((weightOf ω r.x).val env)) ((eventually_nhds_mul_iff (rotation_ne_zero _ _)).2
        (by filter_upwards [hF, hF'] with v h h' using h'.2.1 trivial h))
      intro i hi
      filter_upwards [(eventually_nhds_mul_iff (rotation_ne_zero _ _)).1 (hd i hi), hI' i hi] with v h h' using h'.2 h
    · obtain ⟨δ, hC', hF', hI', hG'⟩ := ((eventually_conditions_rotated hc hC).and
        ((eventually_rotated_eq hC (hu env) (fun _ => rfl) hex hF hbF).and
          (hI.and (eventually_rotated_eq hC (ha env Φ) (fun h => absurd h (by simp)) hex hF hbG)))).exists
      simp only [rotateParameters_update (h0 _ (.head _))] at hF'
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
        · subst h; simp [rotateParameters, h0 _ (.head _)]
        · simp only [rotateParameters, Function.update_of_ne h, mul_inv_cancel_right₀ (rotation_ne_zero _ _)]
          split_ifs with hs
          · rw [h0 s (.tail _ hs)]
          · rfl
      simp only [assign] at hG'
      obtain ⟨hd, hD⟩ := hd (fun n u => Φ n (u * (rotation δ ((weightOf ω r.x).val env))⁻¹) * rotation δ ((weightOf ω n).val env))
        fun i hi => by
          rw [(hI' i hi).self_of_nhds.1]
          exact hasDerivAt_rotated (hΦ i hi) (hwi i hi)
      rw [eventually_nhds_mul_iff (rotation_ne_zero _ _)] at hd
      refine ⟨by filter_upwards [hd, hG'] with v h h' using h'.2.2 h, ?_⟩
      rw [hF'.self_of_nhds.1] at hD
      exact hasDerivAt_of_rotated (hG'.mono fun _ h => h.1) hD
  · rename_i hsh
    simp only [hsh] at h ⊢
    exact substitution_of_rotated hsh hex hc hbF hbG hbI h
  · cases hs

end

end OSR.FractionalPower
