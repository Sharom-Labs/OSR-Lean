module

public import OSR.FractionalPower.PrincipalValues.RotatedBases

@[expose] public section

/-!
# The conditions of a rule for rotated parameters

`CalculusRule.canBeRotated` is the check that a rule says the same for rotated parameters.  `eventually_conditions_rotated` proves the old
conditions for the rotated parameters from the new ones.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The base of a root or power without a variable has a positive integer weight, or the conditions `cs` keep it off the cut. -/
def _root_.OSR.Expr.constantBaseMovesOff (cs : List Condition) (ex : List String) (ω : List (String × Weight)) : Expr → Bool
  | .app2 .root a _ => match a.integerWeight? [] ex ω with
    | none => false
    | some n => decide (0 < n) || a.isKnownOffCut cs
  | .pow a p => (a.exponentialBase? ω).isSome || p.isIntegerExponent cs [] || match a.integerWeight? [] ex ω with
    | none => false
    | some n => decide (0 < n) || a.isKnownOffCut cs
  | _ => true

/-- The weights are the same. -/
def Weight.eq (u v : Weight) : Bool := decide (Weight.addMul u (-1) v = [])

/-- The condition says the same for rotated parameters. -/
def _root_.OSR.Condition.hasWeight (ex : List String) (ω : List (String × Weight)) : Condition → Bool
  | .or c d => c.hasWeight ex ω && d.hasWeight ex ω
  | .ne a b => match a.weight? [] ex ω, b.weight? [] ex ω with
    | some u, some v => a.isZeroTerm || b.isZeroTerm || Weight.eq u v
    | _, _ => (a.exponentialBase? ω).isSome && decide (b = .int 0 ∨ b = .int 1)
  | .eq a b => match a.weight? [] ex ω, b.weight? [] ex ω with
    | some u, some v => a.isZeroTerm || b.isZeroTerm || Weight.eq u v
    | _, _ => false
  | .gt a b | .ge a b => decide (a.weight? [] ex ω = some []) && decide (b.weight? [] ex ω = some [])
  | .int a | .nint a | .rat a | .nrat a => decide (a.weight? [] ex ω = some [])
  | .defined a => (a.weight? [] ex ω).isSome
  | .pred _ y b a => decide (a.weight? [] ex ω = some []) && b.hasNoConstantBases [y] &&
      b.varList.all fun s => decide (weightOf ω s = [])

/-- `e` has the weight `w`, and its roots and powers move off their cuts. -/
def _root_.OSR.Expr.canBeRotated (strict : Bool) (cs : List Condition) (x : String) (holes ex : List String) (ω : List (String × Weight)) (parts : List Expr)
    (w : Weight) (e : Expr) : Bool :=
  (match e.weight? (x :: holes) ex ω with
    | some u => Weight.eq u w
    | none => false) && e.branchedParts.all (Expr.movesOff strict cs x holes ex ω parts) &&
    (x :: holes).all fun s => ((Expr.var s).exponentialBase? ω).isNone

/-- The substitution of the hole `n`, unless it is the bound variable. -/
def _root_.OSR.Calculus.CalculusRule.substitutionOf? (r : CalculusRule) (n : String) : Option Expr :=
  match r.shape with
  | .antiderivSubst => (r.substs.lookup n).bind fun g => if g = .var r.x then none else some g
  | _ => none

/-- The weight of the point at which the antiderivative of the hole `n` is read. -/
def _root_.OSR.Calculus.CalculusRule.pointWeight (r : CalculusRule) (ex : List String) (ω : List (String × Weight)) (n : String) : Weight :=
  match r.substitutionOf? n with
  | some g => (g.weight? (r.x :: r.residualIntegralHoles) ex ω).getD []
  | none => weightOf ω r.x

/-- The residual integral `i` moves by the weight of its hole; `parts` are the roots and powers of the integrand, which say nothing about
the point after a substitution. -/
def _root_.OSR.Calculus.CalculusRule.integralCanBeRotated (r : CalculusRule) (ex : List String) (ω : List (String × Weight))
    (parts : List Expr) (i : String × Expr) : Bool :=
  (match r.substitutionOf? i.1 with
    | some g => g.canBeRotated false r.conditions r.x r.residualIntegralHoles ex ω parts (r.pointWeight ex ω i.1)
    | none => true) &&
  match i.2.weight? (r.x :: r.residualIntegralHoles) ex ((r.x, r.pointWeight ex ω i.1) :: ω) with
  | some w => i.2.canBeRotated false r.conditions r.x r.residualIntegralHoles ex ((r.x, r.pointWeight ex ω i.1) :: ω)
      (if (r.substitutionOf? i.1).isSome then [] else parts) w &&
      Weight.eq (Weight.addMul w 1 (r.pointWeight ex ω i.1)) (weightOf ω i.1)
  | none => false

/-- The new statement follows from the old one by rotating the parameters; `wF` is the weight of the integrand. -/
def _root_.OSR.Calculus.CalculusRule.canBeRotated (r : CalculusRule) (ex : List String) (ω : List (String × Weight)) (wF : Weight)
    (F : Expr) : Bool :=
  (match r.shape with
    | .antideriv | .antiderivRec | .antiderivSubst => true
    | _ => false) && !r.residualIntegralHoles.contains r.x &&
  ex.all (fun s => decide (weightOf ω s = []) && !(r.x :: r.residualIntegralHoles).contains s) &&
  r.conditions.all (fun c => c.hasWeight ex ω && c.branchedParts.all (Expr.constantBaseMovesOff r.conditions ex ω)) &&
  F.canBeRotated true r.conditions r.x r.residualIntegralHoles ex ω F.branchedParts wF &&
  r.result.canBeRotated false r.conditions r.x r.residualIntegralHoles ex ω F.branchedParts (Weight.addMul wF 1 (weightOf ω r.x)) &&
  r.integrals.all (r.integralCanBeRotated ex ω F.branchedParts)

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

theorem conditionHoldsWithPowers_rotated (hδ : 0 < δ) : ∀ c : Condition, c.hasWeight ex ω = true →
    (∀ q ∈ c.branchedParts, RotatesOff E true δ [] ex ω env q) → ConditionHoldsWithPrincipalValues J Q .complexRoots env c →
      ConditionHoldsWithPowers J Q (rotateParameters δ ω env env) c := by
  have key : ∀ {a : Expr} {w : Weight}, a.weight? [] ex ω = some w → (∀ q ∈ a.branchedParts, RotatesOff E true δ [] ex ω env q) →
      evalWithPowers J Q (rotateParameters δ ω env env) a = evalWithPowers J Q env a * rotation δ (w.val env) ∧
      evalArgumentsWithPowers J Q (rotateParameters δ ω env env) a = evalArgumentsWithPowers J Q env a ∧
      (HasValueOffCuts J Q .complexRoots [] env a → DefinedWithPowers J Q (rotateParameters δ ω env env) a) ∧
      (ArgumentsHaveValuesOffCuts J Q .complexRoots [] env a → DefinedArgumentsWithPowers J Q (rotateParameters δ ω env env) a) := fun hw hq => by
    obtain ⟨h1, h2, h3, -⟩ := rotated_value_and_domain (E := E) hδ (by simp) (fun _ _ => rfl) _ hw fun q h => rotatesOff_of_strict (hq q h)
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
    · first
        | cases hc; done
        | obtain ⟨hs, hb⟩ := Bool.and_eq_true_iff.1 hc
          obtain ⟨k, hs⟩ := Option.isSome_iff_exists.1 hs
          obtain ⟨hk, s, rfl⟩ := exists_of_exponentialBase? hs
          have h := h.2.2
          rcases of_decide_eq_true hb with rfl | rfl <;>
            refine ⟨trivial, trivial, ?_⟩ <;>
            simp only [evalWithPowers, rotateParameters, hs, Int.cast_zero, Int.cast_one] at h ⊢
          · rw [Ne, Complex.cpow_eq_zero_iff]
            exact fun h' => h h'.1
          · exact cpow_rotation_ne_one hδ hk h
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
    obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.1 h1
    obtain ⟨c1, c2⟩ := evalBodiesOffCuts_eq_of_hasNoConstantBases (PrincipalValueLaws.complexRootsWithHeads E) env h3
    simp only [ConditionHoldsWithPrincipalValues, c1, c2] at h
    obtain ⟨-, a2, -, a4⟩ := key (of_decide_eq_true h1) hq
    have hb : ∀ n ∈ b.varList, rotateParameters δ ω env env n = env n := fun n hn => by
      simp only [rotateParameters, Expr.exponentialBase?, of_decide_eq_true (List.all_eq_true.1 h2 n hn), hr0]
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

theorem eventually_conditions_rotated {cs : List Condition}
    (hcs : (cs.all fun c => c.hasWeight ex ω && c.branchedParts.all (Expr.constantBaseMovesOff cs ex ω)) = true)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues J Q .complexRoots env c) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c ∈ cs, ConditionHoldsWithPowers J Q (rotateParameters δ ω env env) c := by
  have base : ∀ (a : Expr) (n : ℤ), (decide (0 < n) || a.isKnownOffCut cs) = true →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), RotatesOffCut δ n (evalWithPowers J Q env a) := fun a n h => by
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact eventually_rotatesOffCut_of_pos (of_decide_eq_true h) _
    · rcases eq_zero_or_mem_slitPlane_of_isKnownOffCut hc h with h | h
      · exact .of_forall fun _ => .inl h
      · exact (eventually_rotatesOffCut_of_mem_slitPlane n (t := 0) (f := fun _ => evalWithPowers J Q env a) continuousAt_const h).mono
          fun _ h => h.self_of_nhds
  have part : ∀ q : Expr, q.constantBaseMovesOff cs ex ω = true → ∀ᶠ δ in 𝓝[>] (0 : ℝ), RotatesOff E true δ [] ex ω env q := fun q hq => by
    unfold Expr.constantBaseMovesOff at hq
    split at hq
    · split at hq
      · cases hq
      · rename_i n hn
        exact (base _ n hq).mono fun δ h m hm => .inr (by rw [Option.some.inj (hm.symm.trans hn)]; exact h)
    · rcases Bool.or_eq_true_iff.1 hq with hk | hq
      · rcases Bool.or_eq_true_iff.1 hk with hk | hk
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
          exact .of_forall fun _ => .inr fun m hm => by simp [Expr.integerWeight?, weight?_of_exponentialBase? hk] at hm
        exact .of_forall fun _ => .inl (exists_integer_of_isIntegerExponent hc hk)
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
  filter_upwards [hall, self_mem_nhdsWithin] with δ h hδ c hm
  exact conditionHoldsWithPowers_rotated hδ c (Bool.and_eq_true_iff.1 (hcs c hm)).1 (h c hm) (hc c hm)

end

end OSR.FractionalPower
