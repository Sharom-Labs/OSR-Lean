module

public import OSR.FractionalPower.PrincipalValues.CoveredCuts
public import OSR.FractionalPower.PrincipalValues.RotatedParameters
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The value of an expression for rotated parameters
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

section

variable (E : HeadInterpretation ℂ)

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

/-- Every parameter `s` times `exp(-(δ W s) I)`, and the bases of exponentials to the power `exp(-δ k)`. -/
noncomputable def rotateParameters (δ : ℝ) (ω : List (String × Weight)) (σ ρ : String → ℂ) : String → ℂ :=
  fun s => match (Expr.var s).exponentialBase? ω with
    | some k => ρ s ^ rotation δ (-(k * Complex.I))
    | none => ρ s * rotation δ ((weightOf ω s).val σ)

/-- The integer weight of a base. -/
def _root_.OSR.Expr.integerWeight? (V ex : List String) (ω : List (String × Weight)) (a : Expr) : Option ℤ :=
  (a.weight? V ex ω).bind Weight.integer?

/-- The rotated base of a root or a power is off the cut (with `strict := false`, or it does not move), or the exponent is an integer. -/
def RotatesOff (strict : Bool) (δ : ℝ) (V ex : List String) (ω : List (String × Weight)) (ρ : String → ℂ) : Expr → Prop
  | .app2 .root a _ => ∀ n, a.integerWeight? V ex ω = some n →
      (strict = false ∧ n = 0) ∨ RotatesOffCut δ n (evalWithPowers J Q ρ a)
  | .pow a p => (∃ k : ℤ, evalWithPowers J Q ρ p = k) ∨ ∀ n, a.integerWeight? V ex ω = some n →
      (strict = false ∧ n = 0) ∨ RotatesOffCut δ n (evalWithPowers J Q ρ a)
  | _ => True

/-- The base of a root or a power does not move, or it is off its cut if it varies. -/
def IsOffOrStays (V ex : List String) (ω : List (String × Weight)) (ρ : String → ℂ) (q : Expr) : Prop :=
  (match q with
    | .app2 .root a _ | .pow a _ => a.integerWeight? V ex ω = some 0
    | _ => False) ∨ IsOffPrincipalCut J Q V ρ q

variable {E}

theorem exists_eval_eq_of_exponent? {ex : List String} {σ ρ : String → ℂ} (hσ : ∀ s ∈ ex, ρ s = σ s) :
    ∀ {p : Expr} {q : Weight × ℤ}, p.exponent? ex = some q → q.2 ≠ 0 ∧ evalWithPowers J Q ρ p = q.1.val σ / q.2 := by
  intro p
  induction p with
  | int k => rintro q h; obtain rfl := Option.some.inj h; simp [Weight.val, evalWithPowers]
  | var s =>
    intro q h
    simp only [Expr.exponent?] at h
    split at h
    · rename_i hs
      obtain rfl := Option.some.inj h
      simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at hs
      simp [Weight.val, Weight.atom, evalWithPowers, hσ s hs.1, hs.2]
    · cases h
  | app1 o a ih =>
    intro q h
    cases o <;> simp only [Expr.exponent?, reduceCtorEq] at h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h0, h1⟩ := ih hr
    refine ⟨h0, ?_⟩
    simp only [evalWithPowers, h1, Weight.val_addMul, Weight.val]; push_cast; ring
  | app2 o a b iha ihb =>
    intro q h
    cases o with
    | root => simp only [Expr.exponent?, reduceCtorEq] at h
    | div =>
      cases b with
      | int k =>
        simp only [Expr.exponent?] at h
        split at h
        · cases h
        · rename_i hk
          obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨h0, h1⟩ := iha hr
          refine ⟨mul_ne_zero h0 hk, ?_⟩
          simp only [evalWithPowers, h1]; push_cast; rw [div_div]
      | _ => simp only [Expr.exponent?, reduceCtorEq] at h
    | _ =>
      simp only [Expr.exponent?] at h
      obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨r0, r1⟩ := iha hr
      obtain ⟨s0, s1⟩ := ihb hs
      have r0' : (r.2 : ℂ) ≠ 0 := Int.cast_ne_zero.2 r0
      have s0' : (s.2 : ℂ) ≠ 0 := Int.cast_ne_zero.2 s0
      refine ⟨mul_ne_zero r0 s0, ?_⟩
      simp only [evalWithPowers, r1, s1, Weight.val_addMul, Weight.val_mul, Weight.val]
      push_cast
      field_simp
      try ring
  | pow a p =>
    intro q h
    unfold Expr.exponent? at h
    split at h
    case h_8 he =>
      obtain ⟨rfl, rfl⟩ := Expr.pow.inj he
      split at h
      · cases h
      · rename_i hk
        obtain rfl := Option.some.inj h
        refine ⟨hk, ?_⟩
        change ((_ : ℤ) : ℂ) ^ (((-1 : ℤ)) : ℂ) = _
        rw [Complex.cpow_intCast]
        simp [Weight.val]
    all_goals first | cases h; done | (rename_i he; exact absurd he (by simp))
  | _ => intro q h; simp only [Expr.exponent?, reduceCtorEq] at h

theorem eval_of_isZeroTerm {ρ : String → ℂ} {e : Expr} (h : e.isZeroTerm = true) : evalWithPowers J Q ρ e = 0 := by
  unfold Expr.isZeroTerm at h
  split at h
  · simp [evalWithPowers]
  · simp [evalWithPowers]
  · simp [evalWithPowers]
  · cases h

theorem eval_of_signedIntegerLiteral? {ρ : String → ℂ} {p : Expr} {k : ℤ} (h : p.signedIntegerLiteral? = some k) : evalWithPowers J Q ρ p = k := by
  unfold Expr.signedIntegerLiteral? at h
  split at h
  · obtain rfl := Option.some.inj h; rfl
  · obtain rfl := Option.some.inj h; simp [evalWithPowers]
  · cases h

variable {δ : ℝ} {V ex : List String} {ω : List (String × Weight)} {σ ρ : String → ℂ}

local notation "ϱ" => rotateParameters δ ω σ ρ

/-- The value for rotated parameters, and the two domains. -/
theorem rotated_value_and_domain (hδ : 0 < δ)
    (hV : ∀ s ∈ V, (Expr.var s).exponentialBase? ω = none) (hσ : ∀ s ∈ ex, ρ s = σ s) (e : Expr) : ∀ {w : Weight},
    e.weight? V ex ω = some w → (∀ q ∈ e.branchedParts, RotatesOff E false δ V ex ω ρ q) →
    (evalWithPowers J Q ϱ e = evalWithPowers J Q ρ e * rotation δ (w.val σ)) ∧
    (evalArgumentsWithPowers J Q ϱ e = evalArgumentsWithPowers J Q ρ e) ∧
    ((∀ q ∈ e.branchedParts, RotatesOff E true δ V ex ω ρ q) →
      (HasValueOffCuts J Q .complex V ρ e → DefinedWithPowers J Q ϱ e) ∧
      (ArgumentsHaveValuesOffCuts J Q .complex V ρ e → DefinedArgumentsWithPowers J Q ϱ e)) ∧
    ((∀ q ∈ e.branchedParts, IsOffOrStays E V ex ω ρ q) →
      (DefinedWithPowers J Q ϱ e → HasValueOffCuts J Q .complex V ρ e) ∧
      (DefinedArgumentsWithPowers J Q ϱ e → ArgumentsHaveValuesOffCuts J Q .complex V ρ e)) := by
  have hr0 : ∀ z : ℂ, z * rotation δ (Weight.val σ []) = z := fun z => by simp [Weight.val, rotation_zero]
  induction e with
  | var s =>
    intro w hw _
    simp only [Expr.weight?] at hw
    split at hw
    · cases hw
    rename_i hs
    simp only [Option.not_isSome_iff_eq_none] at hs
    obtain rfl := Option.some.inj hw
    exact ⟨by simp only [evalWithPowers, rotateParameters, hs], rfl, fun _ => ⟨fun _ => trivial, id⟩, fun _ => ⟨fun _ => trivial, id⟩⟩
  | int | const =>
    intro w hw _
    obtain rfl := Option.some.inj hw
    exact ⟨by rw [hr0]; rfl, rfl, fun _ => ⟨fun _ => trivial, id⟩, fun _ => ⟨fun _ => trivial, id⟩⟩
  | nil =>
    intro w hw _
    obtain rfl := Option.some.inj hw
    exact ⟨by rw [hr0]; rfl, rfl, fun _ => ⟨id, id⟩, fun _ => ⟨id, id⟩⟩
  | cons a b iha ihb =>
    intro w hw hq
    simp only [Expr.weight?] at hw
    split at hw
    · rename_i h
      obtain rfl := Option.some.inj hw
      simp only [Expr.branchedParts, List.mem_append] at hq ⊢
      obtain ⟨a1, -, a3, a4⟩ := iha h.1 fun q h => hq q (.inl h)
      obtain ⟨-, b2, b3, b4⟩ := ihb h.2 fun q h => hq q (.inr h)
      rw [hr0] at a1
      refine ⟨by simp [evalWithPowers], by simp only [evalArgumentsWithPowers, a1, b2], fun h => ⟨fun h => h, fun hd => ?_⟩,
        fun h => ⟨fun h => h, fun hd => ?_⟩⟩
      · exact ⟨(a3 fun q hq => h q (.inl hq)).1 hd.1, (b3 fun q hq => h q (.inr hq)).2 hd.2⟩
      · exact ⟨(a4 fun q hq => h q (.inl hq)).1 hd.1, (b4 fun q hq => h q (.inr hq)).2 hd.2⟩
    · cases hw
  | app1 o a ih =>
    intro w hw hq
    by_cases ho : o = .neg
    · subst ho
      obtain ⟨a1, -, a3, a4⟩ := ih (by simpa only [Expr.weight?] using hw) hq
      exact ⟨by simp only [evalWithPowers, a1, neg_mul], rfl, fun h => ⟨(a3 h).1, id⟩, fun h => ⟨(a4 h).1, id⟩⟩
    · by_cases hl : ∃ k, o = .ln ∧ a.exponentialBase? ω = some k
      · obtain ⟨k, rfl, hk⟩ := hl
        simp only [Expr.weight?, hk] at hw
        obtain rfl := Option.some.inj hw
        obtain ⟨hk0, s, rfl⟩ := exists_of_exponentialBase? hk
        have he : ϱ s = ρ s ^ rotation δ (-(k * Complex.I)) := by simp only [rotateParameters, hk]
        have hz : ϱ s ≠ 0 ↔ ρ s ≠ 0 := by rw [he, Ne, Complex.cpow_eq_zero_iff]; simp [rotation_ne_zero]
        refine ⟨?_, rfl, fun _ => ⟨fun h => ⟨trivial, hz.2 h.2⟩, id⟩, fun _ => ⟨fun h => ⟨trivial, hz.1 h.2⟩, id⟩⟩
        change Complex.log (ϱ s) = Complex.log (ρ s) * _
        have hval : Weight.val σ [([Weight.unit], -k)] = -(k * Complex.I) := by simp [Weight.val, Weight.atom]
        rw [hval, he]
        by_cases h0 : ρ s = 0
        · rw [h0, Complex.zero_cpow (rotation_ne_zero _ _), Complex.log_zero, zero_mul]
        · exact (log_cpow_rotation hδ hk0 h0).1
      have hw : (if a.weight? V ex ω = some [] then some [] else none) = some w := by
        cases o <;> first
          | exact hw
          | exact absurd rfl ho
          | (cases hk : a.exponentialBase? ω with
              | some k => exact absurd ⟨k, rfl, hk⟩ hl
              | none => simpa only [Expr.weight?, hk] using hw)
      split at hw
      · rename_i ha
        obtain rfl := Option.some.inj hw
        have hsub : ∀ q ∈ a.branchedParts, q ∈ (Expr.app1 o a).branchedParts := fun q hm => by
          clear hq
          cases o <;> first | exact hm | exact List.mem_cons_of_mem _ hm
        obtain ⟨a1, -, a3, a4⟩ := ih ha fun q h => hq q (hsub q h)
        rw [hr0] at a1
        refine ⟨by rw [hr0]; cases o <;> simp only [evalWithPowers, a1], rfl, fun h => ⟨?_, id⟩, fun h => ⟨?_, id⟩⟩
        · have := (a3 fun q hq => h q (hsub q hq)).1
          cases o <;> simp only [HasValueOffCuts, DefinedWithPowers, a1] <;> first | exact this | exact fun h => ⟨this h.1, h.2⟩
        · have := (a4 fun q hq => h q (hsub q hq)).1
          cases o <;> simp only [HasValueOffCuts, DefinedWithPowers, a1] <;> first | exact this | exact fun h => ⟨this h.1, h.2⟩
      · cases hw
  | head s a ih | fn s a ih =>
    intro w hw hq
    simp only [Expr.weight?] at hw
    split at hw
    · rename_i ha
      obtain rfl := Option.some.inj hw
      obtain ⟨-, a2, a3, a4⟩ := ih ha hq
      refine ⟨by rw [hr0]; simp only [evalWithPowers, a2], rfl, fun h => ⟨fun hd => ?_, id⟩, fun h => ⟨fun hd => ?_, id⟩⟩
      · simp only [HasValueOffCuts] at hd; simp only [DefinedWithPowers, a2]; exact ⟨(a3 h).2 hd.1, hd.2⟩
      · simp only [DefinedWithPowers, a2] at hd; simp only [HasValueOffCuts]; exact ⟨(a4 h).2 hd.1, hd.2⟩
    · cases hw
  | bind s x b a =>
    intro w hw _
    simp only [Expr.weight?] at hw
    split at hw
    · rename_i h
      obtain rfl := Option.some.inj hw
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨⟨c1, c2⟩, c3, c4⟩ := evalWithPowers_and_definedWithPowers_congr J Q (Expr.bind s x b a) (ρ := ϱ) (ρ' := ρ) fun n hn => by
        have := of_decide_eq_true (List.all_eq_true.1 h2 n hn)
        simp only [rotateParameters, Expr.exponentialBase?, this, hr0]
      have L := PrincipalValueLaws.complexWithHeads E
      exact ⟨by rw [hr0]; exact c1, c2, fun _ => ⟨fun h => c3.2 (definedWithPowers_of_hasValueOffCuts L h1 h), id⟩,
        fun _ => ⟨fun h => hasValueOffCuts_of_definedWithPowers L V (c3.1 h), id⟩⟩
    · cases hw
  | app2 o a b iha ihb =>
    intro w hw hq
    by_cases ho : o = .root
    · subst ho
      simp only [Expr.weight?] at hw
      split at hw
      · rename_i hb
        subst hb
        obtain ⟨u, hu, hw⟩ := Option.bind_eq_some_iff.1 hw
        obtain ⟨n, hn, hw⟩ := Option.bind_eq_some_iff.1 hw
        have hun : a.integerWeight? V ex ω = some n := by rw [Expr.integerWeight?, hu]; exact hn
        have hv := Weight.val_of_integer? σ hn
        have hwv : w.val σ = n * 2⁻¹ := by rw [Weight.val_mulDiv? σ two_ne_zero hw]; simp [Weight.val]
        simp only [Expr.branchedParts, List.mem_cons, List.append_nil] at hq ⊢
        obtain ⟨a1, -, a3, a4⟩ := iha hu fun q h => hq q (.inr h)
        rw [hv] at a1
        have hq0 := hq _ (.inl rfl) n hun
        have two : intValue? (((2 : ℤ)) : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 rfl
        refine ⟨?_, rfl, fun h => ⟨fun hd => ?_, id⟩, fun h => ⟨fun hd => ?_, id⟩⟩
        · change evalWithPowers J Q ϱ a ^ (2⁻¹ : ℂ) = evalWithPowers J Q ρ a ^ (2⁻¹ : ℂ) * _
          rw [a1, hwv]
          rcases hq0 with ⟨-, rfl⟩ | h
          · simp [rotation_zero]
          · by_cases h0 : evalWithPowers J Q ρ a = 0
            · simp [h0]
            · exact mul_rotation_cpow h0 h _
        · simp only [HasValueOffCuts] at hd
          refine ⟨(a3 fun q hq => h q (.inr hq)).1 hd.1, trivial, two, ?_⟩
          rw [a1]
          by_cases h0 : evalWithPowers J Q ρ a = 0
          · exact .inr (by rw [h0, zero_mul])
          · exact .inl (mul_rotation_mem_slitPlane h0 ((h _ (.inl rfl) n hun).resolve_left (by simp)))
        · simp only [DefinedWithPowers] at hd
          refine ⟨(a4 fun q hq => h q (.inr hq)).1 hd.1, trivial, ?_⟩
          cases hva : a.variesWith V with
          | false => exact two
          | true =>
            refine ⟨two, ?_⟩
            rcases h _ (.inl rfl) with h | h
            · obtain rfl := Option.some.inj (hun.symm.trans h)
              have h2 := hd.2.2.2
              rw [a1] at h2
              simpa [rotation_zero] using h2
            · simp only [IsOffPrincipalCut, hva] at h
              exact h.resolve_left (by simp)
      · cases hw
    · have hbr : (Expr.app2 o a b).branchedParts = a.branchedParts ++ b.branchedParts := by cases o <;> first | rfl | exact absurd rfl ho
      rw [hbr] at hq ⊢
      simp only [List.mem_append] at hq ⊢
      have parts : ∀ {u v : Weight}, a.weight? V ex ω = some u → b.weight? V ex ω = some v →
          evalWithPowers J Q ϱ a = evalWithPowers J Q ρ a * rotation δ (u.val σ) ∧
          evalWithPowers J Q ϱ b = evalWithPowers J Q ρ b * rotation δ (v.val σ) := fun hu hv =>
        ⟨(iha hu fun q h => hq q (.inl h)).1, (ihb hv fun q h => hq q (.inr h)).1⟩
      have dom : ∀ {u v : Weight}, a.weight? V ex ω = some u → b.weight? V ex ω = some v →
          ((∀ q, q ∈ a.branchedParts ∨ q ∈ b.branchedParts → RotatesOff E true δ V ex ω ρ q) →
            (HasValueOffCuts J Q .complex V ρ (.app2 o a b) → DefinedWithPowers J Q ϱ (.app2 o a b)) ∧
            (ArgumentsHaveValuesOffCuts J Q .complex V ρ (.app2 o a b) → DefinedArgumentsWithPowers J Q ϱ (.app2 o a b))) ∧
          ((∀ q, q ∈ a.branchedParts ∨ q ∈ b.branchedParts → IsOffOrStays E V ex ω ρ q) →
            (DefinedWithPowers J Q ϱ (.app2 o a b) → HasValueOffCuts J Q .complex V ρ (.app2 o a b)) ∧
            (DefinedArgumentsWithPowers J Q ϱ (.app2 o a b) → ArgumentsHaveValuesOffCuts J Q .complex V ρ (.app2 o a b))) := fun hu hv => by
        obtain ⟨-, -, a3, a4⟩ := iha hu fun q h => hq q (.inl h)
        obtain ⟨b1, -, b3, b4⟩ := ihb hv fun q h => hq q (.inr h)
        refine ⟨fun h => ⟨?_, id⟩, fun h => ⟨?_, id⟩⟩
        · have x := (a3 fun q hq => h q (.inl hq)).1
          have y := (b3 fun q hq => h q (.inr hq)).1
          cases o <;> simp only [HasValueOffCuts, DefinedWithPowers, b1, ne_eq, mul_eq_zero, rotation_ne_zero, or_false] <;>
            first | exact absurd rfl ho | exact fun h => ⟨x h.1, y h.2⟩ | exact fun h => ⟨x h.1, y h.2.1, h.2.2⟩
        · have x := (a4 fun q hq => h q (.inl hq)).1
          have y := (b4 fun q hq => h q (.inr hq)).1
          cases o <;> simp only [HasValueOffCuts, DefinedWithPowers, b1, ne_eq, mul_eq_zero, rotation_ne_zero, or_false] <;>
            first | exact absurd rfl ho | exact fun h => ⟨x h.1, y h.2⟩ | exact fun h => ⟨x h.1, y h.2.1, h.2.2⟩
      have sum : ∀ {u v : Weight}, a.weight? V ex ω = some u → b.weight? V ex ω = some v →
          (if b.isZeroTerm then some u else if a.isZeroTerm then some v else if Weight.addMul u (-1) v = [] then some u else none) = some w →
          evalWithPowers J Q ϱ a = evalWithPowers J Q ρ a * rotation δ (w.val σ) ∧
          evalWithPowers J Q ϱ b = evalWithPowers J Q ρ b * rotation δ (w.val σ) := fun {u v} hu hv hw => by
        obtain ⟨a1, b1⟩ := parts hu hv
        split_ifs at hw with h1 h2 h3
        · obtain rfl := Option.some.inj hw
          exact ⟨a1, by rw [eval_of_isZeroTerm h1, eval_of_isZeroTerm h1, zero_mul]⟩
        · obtain rfl := Option.some.inj hw
          exact ⟨by rw [eval_of_isZeroTerm h2, eval_of_isZeroTerm h2, zero_mul], b1⟩
        · obtain rfl := Option.some.inj hw
          have := Weight.val_addMul σ u v (-1)
          rw [h3] at this
          have huv : v.val σ = u.val σ := by simp only [Weight.val] at this; push_cast at this; linear_combination this
          exact ⟨a1, by rw [b1, huv]⟩
      cases o with
      | root => exact absurd rfl ho
      | add | sub =>
        simp only [Expr.weight?] at hw
        obtain ⟨u, hu, hw⟩ := Option.bind_eq_some_iff.1 hw
        obtain ⟨v, hv, hw⟩ := Option.bind_eq_some_iff.1 hw
        obtain ⟨a1, b1⟩ := sum hu hv hw
        exact ⟨by simp only [evalWithPowers, a1, b1]; ring, rfl, dom hu hv⟩
      | mul =>
        simp only [Expr.weight?] at hw
        obtain ⟨u, hu, hw⟩ := Option.bind_eq_some_iff.1 hw
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hw
        obtain ⟨a1, b1⟩ := parts hu hv
        refine ⟨?_, rfl, dom hu hv⟩
        rw [Weight.val_addMul, Int.cast_one, one_mul, rotation_add]
        simp only [evalWithPowers, a1, b1]; ring
      | div =>
        simp only [Expr.weight?] at hw
        obtain ⟨u, hu, hw⟩ := Option.bind_eq_some_iff.1 hw
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hw
        obtain ⟨a1, b1⟩ := parts hu hv
        refine ⟨?_, rfl, dom hu hv⟩
        rw [Weight.val_addMul, Int.cast_neg, Int.cast_one, neg_one_mul, rotation_add, rotation_neg]
        simp only [evalWithPowers, a1, b1, div_eq_mul_inv, mul_inv]; ring
  | pow a p iha ihp =>
    intro w hw hq
    cases hb : a.exponentialBase? ω with
    | some k =>
      simp only [Expr.weight?, hb] at hw
      split at hw
      swap
      · cases hw
      rename_i hp
      obtain rfl := Option.some.inj hw
      obtain ⟨hk0, s, rfl⟩ := exists_of_exponentialBase? hb
      have he : ϱ s = ρ s ^ rotation δ (-(k * Complex.I)) := by simp only [rotateParameters, hb]
      have hz : ϱ s ≠ 0 ↔ ρ s ≠ 0 := by rw [he, Ne, Complex.cpow_eq_zero_iff]; simp [rotation_ne_zero]
      have mp : ∀ q ∈ p.branchedParts, q ∈ (Expr.pow (.var s) p).branchedParts := fun q h =>
        List.mem_append_right _ (List.mem_append_right _ h)
      obtain ⟨p1, -, p3, p4⟩ := ihp hp.2 fun q h => hq q (mp q h)
      have hval : Weight.val σ [([Weight.unit], k)] = k * Complex.I := by simp [Weight.val, Weight.atom]
      rw [hval] at p1
      have hva : (Expr.var s).variesWith V = false := by
        rw [Bool.eq_false_iff]
        intro h
        have : s ∈ V := by simpa [Expr.variesWith, Expr.varList] using h
        exact absurd (hV s this) (by simp [hb])
      refine ⟨?_, rfl, fun h => ⟨fun hd => ?_, id⟩, fun h => ⟨fun hd => ?_, id⟩⟩
      · change ϱ s ^ evalWithPowers J Q ϱ p = ρ s ^ evalWithPowers J Q ρ p * _
        rw [hr0, p1, he]
        have hr : rotation δ (-(k * Complex.I)) * rotation δ (k * Complex.I) = 1 := by rw [← rotation_add, neg_add_cancel, rotation_zero]
        by_cases h0 : ρ s = 0
        · rw [h0, Complex.zero_cpow (rotation_ne_zero _ _)]
          by_cases hp0 : evalWithPowers J Q ρ p = 0
          · rw [hp0, zero_mul]
          · rw [Complex.zero_cpow hp0, Complex.zero_cpow (mul_ne_zero hp0 (rotation_ne_zero _ _))]
        · rw [Complex.cpow_def_of_ne_zero (he ▸ hz.2 h0), (log_cpow_rotation hδ hk0 h0).1, Complex.cpow_def_of_ne_zero h0]
          congr 1
          linear_combination Complex.log (ρ s) * evalWithPowers J Q ρ p * hr
      · simp only [HasValueOffCuts, hva] at hd
        refine ⟨trivial, (p3 fun q hq => h q (mp q hq)).1 hd.2.1, .inr (.inl ?_)⟩
        rcases hd.2.2 with hc | hc
        · exact absurd hc.1 (by simp [hp.1])
        · change ϱ s ∈ Complex.slitPlane
          rw [he]; exact (log_cpow_rotation hδ hk0 hc).2
      · simp only [HasValueOffCuts, hva]
        refine ⟨trivial, (p4 fun q hq => h q (mp q hq)).1 hd.2.1, .inr (hz.1 ?_)⟩
        rcases hd.2.2 with hc | hc | hc
        · exact absurd hc.1 (by simp [hp.1])
        · exact Complex.slitPlane_ne_zero hc
        · exact hc.1
    | none =>
    simp only [Expr.weight?, hb] at hw
    obtain ⟨u, hu, hw⟩ := Option.bind_eq_some_iff.1 hw
    have ma : ∀ q ∈ a.branchedParts, q ∈ (Expr.pow a p).branchedParts := fun q h =>
      List.mem_append_right _ (List.mem_append_left _ h)
    have mp : ∀ q ∈ p.branchedParts, q ∈ (Expr.pow a p).branchedParts := fun q h =>
      List.mem_append_right _ (List.mem_append_right _ h)
    obtain ⟨a1, -, a3, a4⟩ := iha hu fun q h => hq q (ma q h)
    -- a power with an integer exponent
    have int : ∀ k : ℤ, evalWithPowers J Q ρ p = k → evalWithPowers J Q ϱ p = k → w.val σ = k * u.val σ →
        (HasValueOffCuts J Q .complex V ρ p ↔ DefinedWithPowers J Q ϱ p) → _ := fun k h1 h2 hwk hp => by
      have hz : evalWithPowers J Q ϱ a = 0 ↔ evalWithPowers J Q ρ a = 0 := by rw [a1]; simp [rotation_ne_zero]
      have hpd : ∀ {z : ℂ}, z ≠ 0 → (Q).powDefined z (k : ℂ) := fun hz => .inr ⟨hz, k, rfl⟩
      have hne : ∀ {z : ℂ}, (Q).powDefined z (k : ℂ) → z ≠ 0 := fun h => h.elim Complex.slitPlane_ne_zero fun h => h.1
      show (evalWithPowers J Q ϱ (.pow a p) = evalWithPowers J Q ρ (.pow a p) * rotation δ (w.val σ)) ∧
        (evalArgumentsWithPowers J Q ϱ (.pow a p) = evalArgumentsWithPowers J Q ρ (.pow a p)) ∧
        ((∀ q ∈ (Expr.pow a p).branchedParts, RotatesOff E true δ V ex ω ρ q) →
          (HasValueOffCuts J Q .complex V ρ (.pow a p) → DefinedWithPowers J Q ϱ (.pow a p)) ∧
          (ArgumentsHaveValuesOffCuts J Q .complex V ρ (.pow a p) → DefinedArgumentsWithPowers J Q ϱ (.pow a p))) ∧
        ((∀ q ∈ (Expr.pow a p).branchedParts, IsOffOrStays E V ex ω ρ q) →
          (DefinedWithPowers J Q ϱ (.pow a p) → HasValueOffCuts J Q .complex V ρ (.pow a p)) ∧
          (DefinedArgumentsWithPowers J Q ϱ (.pow a p) → ArgumentsHaveValuesOffCuts J Q .complex V ρ (.pow a p)))
      refine ⟨?_, rfl, fun h => ⟨fun hd => ?_, id⟩, fun h => ⟨fun hd => ?_, id⟩⟩
      · change evalWithPowers J Q ϱ a ^ evalWithPowers J Q ϱ p = evalWithPowers J Q ρ a ^ evalWithPowers J Q ρ p * _
        rw [h1, h2, a1, hwk, rotation_int_mul, Complex.cpow_intCast, Complex.cpow_intCast, mul_zpow]
      · simp only [HasValueOffCuts, h1] at hd
        simp only [DefinedWithPowers, h2, hz]
        refine ⟨(a3 fun q hq => h q (ma q hq)).1 hd.1, hp.1 hd.2.1, hd.2.2.imp (fun h => ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun hn => (not_congr hz).2 (h.2 hn)⟩⟩) fun h => hpd fun h0 => ?_⟩
        split at h
        · exact hne h (hz.1 h0)
        · exact h (hz.1 h0)
      · simp only [DefinedWithPowers, h2, hz] at hd
        simp only [HasValueOffCuts, h1]
        refine ⟨(a4 fun q hq => h q (ma q hq)).1 hd.1, hp.2 hd.2.1, hd.2.2.imp (fun h => ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun hn => (not_congr hz).1 (h.2 hn)⟩⟩) fun h => ?_⟩
        have h0 := fun h' => hne h (hz.2 h')
        split
        · exact hpd h0
        · exact h0
    cases hk : p.signedIntegerLiteral? with
    | some k =>
      rw [hk] at hw
      obtain rfl := Option.some.inj hw
      refine int k (eval_of_signedIntegerLiteral? hk) (eval_of_signedIntegerLiteral? hk) (by simp [Weight.val_addMul, Weight.val]) ?_
      unfold Expr.signedIntegerLiteral? at hk
      split at hk
      · exact Iff.rfl
      · exact Iff.rfl
      · cases hk
    | none =>
      rw [hk] at hw
      simp only at hw
      split at hw
      · rename_i hp
        obtain ⟨p1, -, p3, p4⟩ := ihp hp fun q h => hq q (mp q h)
        rw [hr0] at p1
        have hself : Expr.pow a p ∈ (Expr.pow a p).branchedParts := by
          refine List.mem_append_left _ ?_
          split
          · rename_i h; cases p <;> simp [Expr.isIntegerLiteral, Expr.signedIntegerLiteral?] at h hk
          · exact List.mem_singleton_self _
        obtain ⟨n, hn, hwn⟩ : ∃ n, u.integer? = some n ∧ w.val σ = n * evalWithPowers J Q ρ p := by
          split at hw
          · rename_i h0
            subst h0
            obtain rfl := Option.some.inj hw
            exact ⟨0, rfl, by simp [Weight.val]⟩
          · obtain ⟨n, hn, hw⟩ := Option.bind_eq_some_iff.1 hw
            obtain ⟨q, hq, hw⟩ := Option.bind_eq_some_iff.1 hw
            obtain ⟨q0, q1⟩ := exists_eval_eq_of_exponent? (E := E) hσ hq
            exact ⟨n, hn, by rw [Weight.val_mulDiv? σ q0 hw, q1]⟩
        have hun : a.integerWeight? V ex ω = some n := by rw [Expr.integerWeight?, hu]; exact hn
        have hv := Weight.val_of_integer? σ hn
        rw [hv] at a1
        have hz : evalWithPowers J Q ϱ a = 0 ↔ evalWithPowers J Q ρ a = 0 := by rw [a1]; simp [rotation_ne_zero]
        refine ⟨?_, rfl, fun h => ⟨fun hd => ?_, id⟩, fun h => ⟨fun hd => ?_, id⟩⟩
        · change evalWithPowers J Q ϱ a ^ evalWithPowers J Q ϱ p = evalWithPowers J Q ρ a ^ evalWithPowers J Q ρ p * _
          rw [p1, hwn, a1]
          rcases hq _ hself with ⟨k, hk⟩ | h
          · rw [hk, mul_comm (n : ℂ), rotation_int_mul, Complex.cpow_intCast, Complex.cpow_intCast, mul_zpow]
          rcases h n hun with ⟨-, rfl⟩ | h
          · simp [rotation_zero]
          · by_cases h0 : evalWithPowers J Q ρ a = 0
            · by_cases hp0 : evalWithPowers J Q ρ p = 0
              · simp [hp0, rotation_zero]
              · simp [h0, Complex.zero_cpow hp0]
            · exact mul_rotation_cpow h0 h _
        · simp only [HasValueOffCuts] at hd
          simp only [DefinedWithPowers, p1, hz]
          refine ⟨(a3 fun q hq => h q (ma q hq)).1 hd.1, (p3 fun q hq => h q (mp q hq)).1 hd.2.1, hd.2.2.imp (fun h => ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun hn => (not_congr hz).2 (h.2 hn)⟩⟩) fun hd => ?_⟩
          have h0 : evalWithPowers J Q ρ a ≠ 0 := by
            split at hd
            · exact hd.elim Complex.slitPlane_ne_zero fun h => h.1
            · exact hd
          rcases h _ hself with ⟨k, hk⟩ | h
          · exact .inr ⟨fun h => h0 (hz.1 h), k, hk⟩
          · refine .inl ?_
            rw [a1]
            exact mul_rotation_mem_slitPlane h0 ((h n hun).resolve_left (by simp))
        · simp only [DefinedWithPowers, p1, hz] at hd
          simp only [HasValueOffCuts]
          refine ⟨(a4 fun q hq => h q (ma q hq)).1 hd.1, (p4 fun q hq => h q (mp q hq)).1 hd.2.1, hd.2.2.imp (fun h => ⟨h.1, h.2.imp fun _ h => ⟨h.1, fun hn => (not_congr hz).1 (h.2 hn)⟩⟩) fun hd => ?_⟩
          have h0 : evalWithPowers J Q ρ a ≠ 0 := fun h' => hd.elim Complex.slitPlane_ne_zero (fun h => h.1) (hz.2 h')
          cases hva : a.variesWith V with
          | false => exact h0
          | true =>
            rcases h _ hself with h | h
            · obtain rfl := Option.some.inj (hun.symm.trans h)
              rw [a1, Int.cast_zero, rotation_zero, mul_one] at hd
              exact hd
            · simp only [IsOffPrincipalCut, hva] at h
              rcases h.resolve_left (by simp) with (h | h) | h
              · exact .inl h
              · exact absurd h h0
              · exact .inr ⟨h0, h⟩
      · cases hw

end

end OSR.FractionalPower
