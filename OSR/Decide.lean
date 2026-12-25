module

public import OSR.Core.Decide
public import OSR.Rewrite
import all OSR.Core.Decide

@[expose] public section

/-!
# Deciding closed conditions

A condition of a rule mentions metavariables.  Once a match binds them to
closed expressions built from integer literals with `+`, `-`, `×`, `÷`,
unary minus and integer powers, the condition can be decided exactly: such an
expression denotes a rational number, computed by `Expr.ratEval?`, and is
defined wherever that computation succeeds (`ratEval?_sound`).

`Condition.decide?` returns `some b` only for such conditions; `none` means
"cannot decide", and an engine must then leave the rule alone.  A decided
`true` implies the condition in every interpretation of characteristic zero
whose order on rational values is the rational order (`decide?_sound`); the
real and complex interpretations of the registry are such interpretations
(`FieldInterpretation.real_lt_rat`, `FieldInterpretation.complex_lt_rat`).
-/

namespace OSR

section Sound

variable {α : Type} [Field α] [CharZero α]

omit [CharZero α] in
/-- A rational of denominator `1` is cast as its numerator. -/
theorem rat_cast_of_denominator_one {q : ℚ} (h : q.den = 1) : (q : α) = ((q.num : ℤ) : α) := by
  rw [← Rat.cast_intCast, (Rat.den_eq_one_iff q).mp h]

/-- **Soundness of the evaluation.**  A closed expression with a rational value
is defined in every interpretation and denotes that value. -/
theorem Expr.ratEval?_sound (I : FieldInterpretation α) (env : String → α) :
    ∀ (e : Expr) (q : ℚ), e.ratEval? = some q → Defined I env e ∧ eval I env e = (q : α)
  | .int z, q, h => by
    simp only [Expr.ratEval?, Option.some.injEq] at h
    subst h; simp [Defined, eval]
  | .app1 .neg a, q, h => by
    simp only [Expr.ratEval?, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    obtain ⟨hd, hv⟩ := Expr.ratEval?_sound I env a r hr
    exact ⟨hd, by simp [eval, hv]⟩
  | .app2 .add a b, q, h => by
    simp only [Expr.ratEval?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r, hr, s, hs, rfl⟩ := h
    obtain ⟨hda, hva⟩ := Expr.ratEval?_sound I env a r hr
    obtain ⟨hdb, hvb⟩ := Expr.ratEval?_sound I env b s hs
    exact ⟨⟨hda, hdb⟩, by simp [eval, hva, hvb]⟩
  | .app2 .sub a b, q, h => by
    simp only [Expr.ratEval?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r, hr, s, hs, rfl⟩ := h
    obtain ⟨hda, hva⟩ := Expr.ratEval?_sound I env a r hr
    obtain ⟨hdb, hvb⟩ := Expr.ratEval?_sound I env b s hs
    exact ⟨⟨hda, hdb⟩, by simp [eval, hva, hvb]⟩
  | .app2 .mul a b, q, h => by
    simp only [Expr.ratEval?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r, hr, s, hs, rfl⟩ := h
    obtain ⟨hda, hva⟩ := Expr.ratEval?_sound I env a r hr
    obtain ⟨hdb, hvb⟩ := Expr.ratEval?_sound I env b s hs
    exact ⟨⟨hda, hdb⟩, by simp [eval, hva, hvb]⟩
  | .app2 .div a b, q, h => by
    simp only [Expr.ratEval?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, s, hs, h⟩ := h
    split at h
    · cases h
    · rename_i hs0
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨hda, hva⟩ := Expr.ratEval?_sound I env a r hr
      obtain ⟨hdb, hvb⟩ := Expr.ratEval?_sound I env b s hs
      refine ⟨⟨hda, hdb, by rw [hvb]; exact_mod_cast hs0⟩, by simp [eval, hva, hvb]⟩
  | .pow a e, q, h => by
    simp only [Expr.ratEval?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, k, hk, h⟩ := h
    split at h
    · rename_i hden
      split at h
      · cases h
      · rename_i hz
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hda, hva⟩ := Expr.ratEval?_sound I env a r hr
        obtain ⟨hde, hve⟩ := Expr.ratEval?_sound I env e k hk
        have hkint : (k : α) = ((k.num : ℤ) : α) := rat_cast_of_denominator_one hden
        have hint : I.toInt? (eval I env e) = some k.num := by
          rw [hve, hkint]; exact I.toInt?_cast _
        refine ⟨⟨hda, hde, k.num, hint, fun hneg => ?_⟩, ?_⟩
        · rw [hva]
          have : r ≠ 0 := fun h0 => hz ⟨hneg, h0⟩
          exact_mod_cast this
        · rw [eval_pow_of_toInt?_eq_some hint, hva]; push_cast; rfl
    · cases h

end Sound

/-- **Soundness of the decision.**  A condition decided `true` holds, in every
interpretation of characteristic zero whose order on rational values is the
rational order. -/
theorem Condition.decide?_sound {α : Type} [Field α] [CharZero α] (I : FieldInterpretation α)
    (hlt : ∀ q r : ℚ, I.lt (q : α) (r : α) ↔ q < r) (env : String → α) :
    ∀ c : Condition, c.decide? = some true → c.Holds I env
  | .ne a b, h => by
    simp only [decide?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨q, hq, r, hr, hne⟩ := h
    obtain ⟨hda, hva⟩ := Expr.ratEval?_sound I env a q hq
    obtain ⟨hdb, hvb⟩ := Expr.ratEval?_sound I env b r hr
    refine ⟨hda, hdb, ?_⟩
    rw [hva, hvb]; exact_mod_cast hne
  | .gt a b, h => by
    simp only [decide?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨r, hr, q, hq, hlt'⟩ := h
    obtain ⟨hdb, hvb⟩ := Expr.ratEval?_sound I env b r hr
    obtain ⟨hda, hva⟩ := Expr.ratEval?_sound I env a q hq
    refine ⟨hda, hdb, ?_⟩
    rw [hva, hvb]; exact (hlt r q).2 hlt'
  | .eq a b, h => by
    simp only [decide?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨q, hq, r, hr, heq⟩ := h
    obtain ⟨hda, hva⟩ := Expr.ratEval?_sound I env a q hq
    obtain ⟨hdb, hvb⟩ := Expr.ratEval?_sound I env b r hr
    refine ⟨hda, hdb, ?_⟩
    rw [hva, hvb, heq]
  | .int a, h => by
    simp only [decide?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨q, hq, hden⟩ := h
    obtain ⟨hda, hva⟩ := Expr.ratEval?_sound I env a q hq
    refine ⟨hda, q.num, ?_⟩
    rw [hva, rat_cast_of_denominator_one hden]
    exact I.toInt?_cast _
  | .ge a b, h => by
    simp only [decide?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨r, hr, q, hq, hle⟩ := h
    obtain ⟨hdb, hvb⟩ := Expr.ratEval?_sound I env b r hr
    obtain ⟨hda, hva⟩ := Expr.ratEval?_sound I env a q hq
    refine ⟨hda, hdb, ?_⟩
    rw [hva, hvb]
    rcases lt_or_eq_of_le hle with hlt' | heq
    · exact Or.inl ((hlt r q).2 hlt')
    · exact Or.inr (by rw [heq])
  | .nint a, h => by
    simp only [decide?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨q, hq, hden⟩ := h
    obtain ⟨hda, hva⟩ := Expr.ratEval?_sound I env a q hq
    refine ⟨hda, fun ⟨n, hn⟩ => hden ?_⟩
    have h1 : ((q : ℚ) : α) = ((n : ℚ) : α) := by
      rw [← hva, (I.toInt?_eq _ _).1 hn]; push_cast; rfl
    have h2 : q = (n : ℚ) := Rat.cast_injective h1
    rw [h2]; rfl
  | .rat a, h => by
    simp only [decide?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨q, hq, -⟩ := h
    obtain ⟨hda, hva⟩ := Expr.ratEval?_sound I env a q hq
    exact ⟨hda, q, hva⟩
  | .nrat _, h | .pred _ _ _ _, h => by simp [decide?] at h
  | .defined a, h => by
    simp only [decide?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨q, hq, -⟩ := h
    exact (Expr.ratEval?_sound I env a q hq).1
  | .or c d, h => by
    have hc := decide?_sound I hlt env c
    have hd := decide?_sound I hlt env d
    simp only [decide?] at h
    revert h
    rcases hdc : c.decide? with _ | _ | _ <;> rcases hdd : d.decide? with _ | _ | _ <;>
      simp_all [Holds]

theorem FieldInterpretation.real_lt_ratCast_iff : ∀ q r : ℚ, real.lt (q : ℝ) (r : ℝ) ↔ q < r := by
  intro q r; simp only [real]; exact_mod_cast Iff.rfl

theorem FieldInterpretation.complex_lt_ratCast_iff : ∀ q r : ℚ, complex.lt (q : ℂ) (r : ℂ) ↔ q < r := by
  intro q r
  simp only [complex, Complex.ratCast_im, Complex.ratCast_re, true_and]
  exact_mod_cast Iff.rfl

/-- A substituted condition that holds gives the condition under the
assignment induced by the substitution. -/
theorem Condition.holds_of_holds_subst {α : Type} [Field α] (I : FieldInterpretation α) (env : String → α) (σ : Substitution) :
    ∀ c : Condition, (c.subst σ).Holds I env → c.Holds I (σ.inducedAssignment I env)
  | .ne a b, ⟨ha, hb, hv⟩ => by
    refine ⟨((defined_substitution I env σ a).1 ha).1, ((defined_substitution I env σ b).1 hb).1, ?_⟩
    rwa [eval_substitution, eval_substitution] at hv
  | .gt a b, ⟨ha, hb, hv⟩ => by
    refine ⟨((defined_substitution I env σ a).1 ha).1, ((defined_substitution I env σ b).1 hb).1, ?_⟩
    rwa [eval_substitution, eval_substitution] at hv
  | .eq a b, ⟨ha, hb, hv⟩ => by
    refine ⟨((defined_substitution I env σ a).1 ha).1, ((defined_substitution I env σ b).1 hb).1, ?_⟩
    rwa [eval_substitution, eval_substitution] at hv
  | .int a, ⟨ha, n, hn⟩ => by
    refine ⟨((defined_substitution I env σ a).1 ha).1, n, ?_⟩
    rwa [eval_substitution] at hn
  | .ge a b, ⟨ha, hb, hv⟩ => by
    refine ⟨((defined_substitution I env σ a).1 ha).1, ((defined_substitution I env σ b).1 hb).1, ?_⟩
    rwa [eval_substitution, eval_substitution] at hv
  | .or c d, h => by
    rcases h with h | h
    · exact Or.inl (holds_of_holds_subst I env σ c h)
    · exact Or.inr (holds_of_holds_subst I env σ d h)
  | .nint a, ⟨ha, hn⟩ => by
    refine ⟨((defined_substitution I env σ a).1 ha).1, ?_⟩
    rwa [eval_substitution] at hn
  | .rat a, ⟨ha, q, hq⟩ => by
    refine ⟨((defined_substitution I env σ a).1 ha).1, q, ?_⟩
    rwa [eval_substitution] at hq
  | .nrat a, ⟨ha, hn⟩ => by
    refine ⟨((defined_substitution I env σ a).1 ha).1, ?_⟩
    rwa [eval_substitution] at hn
  | .defined a, ha => ((defined_substitution I env σ a).1 ha).1
  | .pred s x b a, ⟨hA, hS, hP⟩ => by
    have hf := fresh_not_mem_varList_apply σ x b
    obtain ⟨hA', -⟩ := (definedArguments_substitution I env σ a).1 hA
    obtain ⟨hS', hSv⟩ := (definedSomewhere_substitution I env σ x _ b hf).1 hS
    refine ⟨hA', hS', ?_⟩
    rwa [evalBodiesAsFunctions_substitution I env σ x _ b hf hSv, evalArguments_substitution] at hP

end OSR
