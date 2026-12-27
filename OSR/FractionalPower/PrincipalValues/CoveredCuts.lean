module

public import OSR.FractionalPower.PrincipalValues.AnalyticRadicands
public import OSR.FractionalPower.PrincipalValues.Laws
public import OSR.FractionalPower.PrincipalValues.OffTurnedCut
import Mathlib.Data.String.Basic

@[expose] public section

/-!
# Radicands that the integrand keeps off the cut

A result can be read with the turned branch if each radicand in it is constant, or is a radicand of the integrand as well:
then it is off the cut near every point where the integrand has a value.  `Expr.isCoveredBy` checks this from the text, and
`eventually_isOffTurnedCut` and `eventually_isOffPrincipalCut` say what follows from it.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-! ## Exponents -/

/-- Numerator and denominator of a fraction that is written out. -/
def _root_.OSR.Expr.fraction? : Expr → Option (ℤ × ℤ)
  | .int n => some (n, 1)
  | .app1 .neg a => a.fraction?.map fun q => (-q.1, q.2)
  | .app2 .div a b =>
    match a.fraction?, b.fraction? with
    | some p, some q => if q.1 = 0 then none else some (p.1 * q.2, p.2 * q.1)
    | _, _ => none
  | .app2 .mul a b =>
    match a.fraction?, b.fraction? with
    | some p, some q => some (p.1 * q.1, p.2 * q.2)
    | _, _ => none
  | .pow (.int n) (.int k) => if n ≠ 0 ∧ k = -1 then some (1, n) else none
  | _ => none

/-- A fraction that is written out and is not an integer. -/
def _root_.OSR.Expr.isNonIntegerFraction (e : Expr) : Bool :=
  match e.fraction? with
  | some q => decide (¬ q.2 ∣ q.1)
  | none => false

/-- `e` is in the list. -/
def _root_.OSR.Expr.isOneOf (ps : List Expr) (e : Expr) : Bool := ps.any fun p => decide (p = e)

theorem mem_of_isOneOf {ps : List Expr} {e : Expr} (h : e.isOneOf ps = true) : e ∈ ps := by
  obtain ⟨p, hp, h⟩ := List.any_eq_true.1 h
  exact of_decide_eq_true h ▸ hp

/-- The value is an integer if those of `ps` are. -/
def _root_.OSR.Expr.isIntegerIf (ps : List Expr) : Expr → Bool
  | .int _ => true
  | .app1 .neg a => (Expr.app1 .neg a).isOneOf ps || a.isIntegerIf ps
  | .app2 .add a b => (Expr.app2 .add a b).isOneOf ps || (a.isIntegerIf ps && b.isIntegerIf ps)
  | .app2 .sub a b => (Expr.app2 .sub a b).isOneOf ps || (a.isIntegerIf ps && b.isIntegerIf ps)
  | .app2 .mul a b => (Expr.app2 .mul a b).isOneOf ps || (a.isIntegerIf ps && b.isIntegerIf ps)
  | e => e.isOneOf ps

/-! ## Radicands -/

/-- `a` is the radicand of a root, or the base of a power with a fraction as exponent, in the list. -/
def _root_.OSR.Expr.isRadicandIn (parts : List Expr) (a : Expr) : Bool :=
  parts.any fun
    | .app2 .root b _ => decide (b = a)
    | .pow b p => decide (b = a) && p.isNonIntegerFraction
    | _ => false

/-- The constant exponents of `a` in the list. -/
def _root_.OSR.Expr.exponentsIn (varying : List String) (parts : List Expr) (a : Expr) : List Expr :=
  parts.filterMap fun
    | .pow b p => if b = a ∧ p.variesWith varying = false then some p else none
    | _ => none

/-- The base of `e` is constant, or the parts `parts` of the integrand keep it off the cut.  The exponents `ks` are integers wherever those of
`x` in the integrand are. -/
def _root_.OSR.Expr.isCoveredBy (x : String) (holes : List String) (parts : List Expr) (ks : List Expr := []) : Expr → Bool
  | .app1 .ln a | .app2 .root a _ => !a.variesWith (x :: holes) ||
      (a.isAnalyticIn x && !a.variesWith holes && a.isRadicandIn parts)
  | .pow a p => !a.variesWith (x :: holes) ||
      (a.isAnalyticIn x && !a.variesWith holes &&
        (a.isRadicandIn parts || (!p.variesWith (x :: holes) && p.isIntegerIf (a.exponentsIn (x :: holes) parts ++ if a = .var x then ks else []))))
  | _ => true

section

variable {E : HeadInterpretation ℂ} {ρ : String → ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

theorem evalWithPowers_of_fraction? : ∀ {e : Expr} {q : ℤ × ℤ}, e.fraction? = some q →
    q.2 ≠ 0 ∧ evalWithPowers J Q ρ e = q.1 / q.2
  | .int n, q, h => by
    obtain rfl := Option.some.inj h
    simp [evalWithPowers]
  | .app1 .neg a, q, h => by
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := evalWithPowers_of_fraction? hp
    exact ⟨h1, by simp only [evalWithPowers, h2]; push_cast; ring⟩
  | .app2 .div a b, q, h => by
    simp only [Expr.fraction?] at h
    split at h
    · rename_i p r hp hr
      split at h
      · cases h
      · rename_i h0
        obtain rfl := Option.some.inj h
        obtain ⟨h1, h2⟩ := evalWithPowers_of_fraction? hp
        obtain ⟨h3, h4⟩ := evalWithPowers_of_fraction? hr
        refine ⟨mul_ne_zero h1 h0, ?_⟩
        simp only [evalWithPowers, h2, h4]
        push_cast
        rw [div_div_div_eq]
    · cases h
  | .app2 .mul a b, q, h => by
    simp only [Expr.fraction?] at h
    split at h
    · rename_i p r hp hr
      obtain rfl := Option.some.inj h
      obtain ⟨h1, h2⟩ := evalWithPowers_of_fraction? hp
      obtain ⟨h3, h4⟩ := evalWithPowers_of_fraction? hr
      refine ⟨mul_ne_zero h1 h3, ?_⟩
      simp only [evalWithPowers, h2, h4]
      push_cast
      rw [div_mul_div_comm]
    · cases h
  | .pow (.int n) (.int k), q, h => by
    simp only [Expr.fraction?] at h
    split at h
    · rename_i hk
      obtain rfl := Option.some.inj h
      refine ⟨hk.1, ?_⟩
      change ((n : ℂ) ^ ((k : ℤ) : ℂ)) = _
      rw [Complex.cpow_intCast, hk.2, zpow_neg_one, Int.cast_one, one_div]
    · cases h

theorem not_integer_of_isNonIntegerFraction {e : Expr} (h : e.isNonIntegerFraction = true) :
    ¬ ∃ k : ℤ, evalWithPowers J Q ρ e = k := by
  rintro ⟨k, hk⟩
  unfold Expr.isNonIntegerFraction at h
  split at h
  · rename_i q hq
    obtain ⟨h0, h1⟩ := evalWithPowers_of_fraction? (E := E) (ρ := ρ) hq
    refine of_decide_eq_true h ⟨k, ?_⟩
    rw [h1, div_eq_iff (Int.cast_ne_zero.2 h0)] at hk
    rw [mul_comm]
    exact_mod_cast hk
  · cases h

theorem integer_of_isIntegerIf {ps : List Expr} (hp : ∀ p ∈ ps, ∃ k : ℤ, evalWithPowers J Q ρ p = k) :
    ∀ e : Expr, e.isIntegerIf ps = true → ∃ k : ℤ, evalWithPowers J Q ρ e = k := by
  intro e
  induction e with
  | int n => exact fun _ => ⟨n, by simp only [evalWithPowers]⟩
  | app1 o a ih =>
    intro h
    cases o with
    | neg =>
      simp only [Expr.isIntegerIf, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hp _ (mem_of_isOneOf h)
      · obtain ⟨k, hk⟩ := ih h
        exact ⟨-k, by simp only [evalWithPowers, hk]; push_cast; rfl⟩
    | _ => exact hp _ (mem_of_isOneOf h)
  | app2 o a b iha ihb =>
    intro h
    cases o with
    | add | sub | mul =>
      simp only [Expr.isIntegerIf, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h
      · exact hp _ (mem_of_isOneOf h)
      · obtain ⟨k, hk⟩ := iha h.1
        obtain ⟨m, hm⟩ := ihb h.2
        first
          | exact ⟨k + m, by simp only [evalWithPowers, hk, hm]; push_cast; rfl⟩
          | exact ⟨k - m, by simp only [evalWithPowers, hk, hm]; push_cast; rfl⟩
          | exact ⟨k * m, by simp only [evalWithPowers, hk, hm]; push_cast; rfl⟩
    | _ => exact hp _ (mem_of_isOneOf h)
  | _ => exact fun h => hp _ (mem_of_isOneOf h)

end

section

variable {I : FieldInterpretation ℂ} {P : PowerExtension I} {ρ : String → ℂ}

/-- A logarithm, root, or power in an expression with a value has a value. -/
theorem hasValueOffCuts_of_mem_branchedParts {V : PrincipalDomain ℂ} {varying : List String} {q : Expr} (e : Expr) :
    q ∈ e.branchedParts → (HasValueOffCuts I P V varying ρ e → HasValueOffCuts I P V varying ρ q) ∧
      (ArgumentsHaveValuesOffCuts I P V varying ρ e → HasValueOffCuts I P V varying ρ q) := by
  induction e with
  | var | int | const | nil => intro h; simp [Expr.branchedParts] at h
  | app1 o a ih =>
    intro h
    refine ⟨fun hd => ?_, fun hd => by simp [ArgumentsHaveValuesOffCuts] at hd⟩
    have ha : HasValueOffCuts I P V varying ρ a := by
      cases o <;> simp only [HasValueOffCuts] at hd <;> first | exact hd | exact hd.1
    cases o with
    | ln => exact (List.mem_cons.1 h).elim (fun h => h ▸ hd) fun h => (ih h).1 ha
    | _ => exact (ih h).1 ha
  | app2 o a b iha ihb =>
    intro h
    refine ⟨fun hd => ?_, fun hd => by simp [ArgumentsHaveValuesOffCuts] at hd⟩
    have hab : HasValueOffCuts I P V varying ρ a ∧ HasValueOffCuts I P V varying ρ b := by
      cases o <;> simp only [HasValueOffCuts] at hd <;> first | exact hd | exact ⟨hd.1, hd.2.1⟩
    have key : q ∈ a.branchedParts ++ b.branchedParts → HasValueOffCuts I P V varying ρ q := fun h =>
      (List.mem_append.1 h).elim (fun h => (iha h).1 hab.1) fun h => (ihb h).1 hab.2
    cases o with
    | root => exact (List.mem_cons.1 h).elim (fun h => h ▸ hd) key
    | _ => exact key h
  | pow a p iha ihp =>
    intro h
    refine ⟨fun hd => ?_, fun hd => by simp [ArgumentsHaveValuesOffCuts] at hd⟩
    have hab := hd
    simp only [HasValueOffCuts] at hab
    rcases List.mem_append.1 h with h | h
    · split at h
      · cases h
      · exact List.mem_singleton.1 h ▸ hd
    · exact (List.mem_append.1 h).elim (fun h => (iha h).1 hab.1) fun h => (ihp h).1 hab.2.1
  | cons a b iha ihb =>
    intro h
    refine ⟨fun hd => by simp [HasValueOffCuts] at hd, fun hd => ?_⟩
    simp only [ArgumentsHaveValuesOffCuts] at hd
    exact (List.mem_append.1 h).elim (fun h => (iha h).1 hd.1) fun h => (ihb h).2 hd.2
  | head s a ih | fn s a ih =>
    intro h
    exact ⟨fun hd => (ih h).2 (by simp only [HasValueOffCuts] at hd; exact hd.1), fun hd => by simp [ArgumentsHaveValuesOffCuts] at hd⟩
  | bind s x b a _ ih =>
    intro h
    exact ⟨fun hd => (ih h).2 (by simp only [HasValueOffCuts] at hd; exact hd.1), fun hd => by simp [ArgumentsHaveValuesOffCuts] at hd⟩

/-- The base of a root or power is constant, off the cut, or 0, or the exponent is an integer. -/
def IsOffPrincipalCut (I : FieldInterpretation ℂ) (P : PowerExtension I) (varying : List String) (ρ : String → ℂ) : Expr → Prop
  | .app2 .root a _ => a.variesWith varying = false ∨ evalWithPowers I P ρ a ∈ Complex.slitPlane ∨ evalWithPowers I P ρ a = 0
  | .pow a p => a.variesWith varying = false ∨ (evalWithPowers I P ρ a ∈ Complex.slitPlane ∨ evalWithPowers I P ρ a = 0) ∨
      ∃ k : ℤ, evalWithPowers I P ρ p = k
  | _ => True

end

theorem branchedParts_eq_nil_of_mem_elements {e : Expr} : ∀ {b : Expr}, b.branchedParts = [] → e ∈ b.elements → e.branchedParts = []
  | .cons b bs, hb, he => by
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 hb
    rcases List.mem_cons.1 he with rfl | he
    · exact h1
    · exact branchedParts_eq_nil_of_mem_elements h2 he
  | .var _, _, he | .int _, _, he | .const _, _, he | .app1 _ _, _, he | .app2 _ _ _, _, he | .pow _ _, _, he | .nil, _, he
  | .head _ _, _, he | .fn _ _, _, he | .bind _ _ _ _, _, he => by cases he

section

variable {E : HeadInterpretation ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

/-- Without logarithms, roots, and non-integer powers the two domains agree, if inverse functions of constants stay off their cuts. -/
theorem definedWithPowers_of_branchedParts_eq_nil {V : List String} {ρ : String → ℂ} (e : Expr) : e.branchedParts = [] →
    (HasValueOffCuts J Q .complexRoots V ρ e → DefinedWithPowers J Q ρ e) ∧
      (ArgumentsHaveValuesOffCuts J Q .complexRoots V ρ e → DefinedArgumentsWithPowers J Q ρ e) := by
  induction e with
  | var | int | const | nil => intro _; simp [DefinedWithPowers, HasValueOffCuts, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]
  | app1 o a ih =>
    intro h
    have ha := (ih (by cases o <;> first | exact h | cases h)).1
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases hv : a.variesWith V <;> cases o <;> simp only [DefinedWithPowers, HasValueOffCuts, hv] <;> first
      | exact ha
      | exact And.imp_left ha
  | app2 o a b iha ihb =>
    intro h
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases o with
    | root => cases h
    | _ =>
      obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
      simp only [DefinedWithPowers, HasValueOffCuts]
      first
        | exact And.imp (iha h1).1 (ihb h2).1
        | exact And.imp (iha h1).1 (And.imp_left (ihb h2).1)
  | pow a p iha ihp =>
    intro h
    obtain ⟨h0, h⟩ := List.append_eq_nil_iff.1 h
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases p with
    | int n =>
      simp only [DefinedWithPowers, HasValueOffCuts, evalWithPowers]
      refine And.imp (iha h1).1 (And.imp_right (Or.imp_right fun h => ?_))
      cases hv : a.variesWith V <;> simp only [hv] at h
      · exact .inr ⟨h, n, rfl⟩
      · exact h
    | _ => simp [Expr.isIntegerLiteral] at h0
  | cons a b iha ihb =>
    intro h
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 h
    exact ⟨by simp [HasValueOffCuts], by
      simp only [DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]; exact And.imp (iha h1).1 (ihb h2).2⟩
  | head s a ih | fn s a ih =>
    intro h
    exact ⟨by simp only [DefinedWithPowers, HasValueOffCuts]; exact And.imp_left (ih h).2, by simp [ArgumentsHaveValuesOffCuts]⟩
  | bind s x b a _ ih =>
    intro h
    exact ⟨by simp only [DefinedWithPowers, HasValueOffCuts]; exact And.imp_left (ih h).2, by simp [ArgumentsHaveValuesOffCuts]⟩

/-- An expression with a value has one off the cuts if its varying bases are off the cut. -/
theorem hasValueOffCuts_of_isOffPrincipalCut {V : List String} {ρ : String → ℂ} (e : Expr) :
    (∀ q ∈ e.branchedParts, IsOffPrincipalCut J Q V ρ q) →
      (HasValueOffCuts J Q .complexRoots [] ρ e → HasValueOffCuts J Q .complexRoots V ρ e) ∧
      (ArgumentsHaveValuesOffCuts J Q .complexRoots [] ρ e → ArgumentsHaveValuesOffCuts J Q .complexRoots V ρ e) := by
  have hv : ∀ a : Expr, a.variesWith [] = false := fun a => by simp [Expr.variesWith]
  induction e with
  | var | int | const | nil => intro _; simp [HasValueOffCuts, ArgumentsHaveValuesOffCuts]
  | app1 o a ih =>
    intro h
    have ha := (ih fun q hq => h q (by cases o <;> first | exact hq | exact List.mem_cons_of_mem _ hq)).1
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases hc : a.variesWith V <;> cases o <;> simp only [HasValueOffCuts, hv, hc] <;> first | exact ha | exact And.imp_left ha
  | app2 o a b iha ihb =>
    intro h
    have h' : ∀ q ∈ a.branchedParts ++ b.branchedParts, IsOffPrincipalCut J Q V ρ q := fun q hq => h q (by
      cases o <;> first | exact hq | exact List.mem_cons_of_mem _ hq)
    have ha := (iha fun q hq => h' q (List.mem_append_left _ hq)).1
    have hb := (ihb fun q hq => h' q (List.mem_append_right _ hq)).1
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases o with
    | root =>
      have hr : IsOffPrincipalCut J Q V ρ (.app2 .root a b) := h _ (List.mem_cons_self ..)
      simp only [HasValueOffCuts, hv]
      refine And.imp ha (And.imp hb fun h2 => ?_)
      cases hc : a.variesWith V with
      | false => exact h2
      | true => exact ⟨h2, hr.resolve_left (by simp [hc])⟩
    | _ => simp only [HasValueOffCuts]; first | exact And.imp ha hb | exact And.imp ha (And.imp_left hb)
  | pow a p iha ihp =>
    intro h
    have ha := (iha fun q hq => h q (List.mem_append_right _ (List.mem_append_left _ hq))).1
    have hb := (ihp fun q hq => h q (List.mem_append_right _ (List.mem_append_right _ hq))).1
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    simp only [HasValueOffCuts, hv]
    refine And.imp ha (And.imp hb (Or.imp_right fun h0 => ?_))
    cases hc : a.variesWith V with
    | false => exact h0
    | true =>
      have hr : (evalWithPowers J Q ρ a ∈ Complex.slitPlane ∨ evalWithPowers J Q ρ a = 0) ∨ ∃ k : ℤ, evalWithPowers J Q ρ p = k := by
        by_cases hi : p.isIntegerLiteral = true
        · cases p with
          | int n => exact .inr ⟨n, by simp only [evalWithPowers]⟩
          | _ => simp [Expr.isIntegerLiteral] at hi
        · have : IsOffPrincipalCut J Q V ρ (.pow a p) := h (.pow a p) (List.mem_append_left _ (by simp [hi]))
          exact this.resolve_left (by simp [hc])
      rcases hr with (hr | hr) | hr
      · exact .inl hr
      · exact absurd hr h0
      · exact .inr ⟨h0, hr⟩
  | cons a b iha ihb =>
    intro h
    exact ⟨by simp [HasValueOffCuts], by
      simp only [ArgumentsHaveValuesOffCuts]
      exact And.imp (iha fun q hq => h q (List.mem_append_left _ hq)).1 (ihb fun q hq => h q (List.mem_append_right _ hq)).2⟩
  | head s a ih | fn s a ih =>
    intro h
    exact ⟨by simp only [HasValueOffCuts]; exact And.imp_left (ih h).2, by simp [ArgumentsHaveValuesOffCuts]⟩
  | bind s x b a _ ih =>
    intro h
    exact ⟨by simp only [HasValueOffCuts]; exact And.imp_left (ih h).2, by simp [ArgumentsHaveValuesOffCuts]⟩

end

end OSR.FractionalPower
