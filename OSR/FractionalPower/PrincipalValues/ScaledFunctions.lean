module

public import OSR.FractionalPower.PrincipalValues.Statement

@[expose] public section

/-!
# A parameter in front of a function variable

`e.withFactors L` has `c * f(…)` in place of `f(…)` for every `(f, c)` in `L`.  With the number `κ f` for the parameter `c` it means what `e`
means when `f` is read as `κ f` times its old reading, with the same domain (`HeadInterpretation.scaleFunctions`, `sameReading`).
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus

/-- `c * f(…)` in place of `f(…)`, for every `(f, c)` in the list. -/
def _root_.OSR.Expr.withFactors (L : List (String × String)) : Expr → Expr
  | .fn f a => match L.lookup f with
    | some c => .app2 .mul (.var c) (.fn f (a.withFactors L))
    | none => .fn f (a.withFactors L)
  | .app1 o a => .app1 o (a.withFactors L)
  | .app2 o a b => .app2 o (a.withFactors L) (b.withFactors L)
  | .pow a p => .pow (a.withFactors L) (p.withFactors L)
  | .cons a b => .cons (a.withFactors L) (b.withFactors L)
  | .head s a => .head s (a.withFactors L)
  | .bind s x b a => .bind s x (b.withFactors L) (a.withFactors L)
  | .var n => .var n
  | .int n => .int n
  | .const c => .const c
  | .nil => .nil

/-- `Expr.withFactors` in a condition. -/
def _root_.OSR.Condition.withFactors (L : List (String × String)) : Condition → Condition
  | .ne a b => .ne (a.withFactors L) (b.withFactors L)
  | .gt a b => .gt (a.withFactors L) (b.withFactors L)
  | .eq a b => .eq (a.withFactors L) (b.withFactors L)
  | .ge a b => .ge (a.withFactors L) (b.withFactors L)
  | .int a => .int (a.withFactors L)
  | .nint a => .nint (a.withFactors L)
  | .rat a => .rat (a.withFactors L)
  | .nrat a => .nrat (a.withFactors L)
  | .defined a => .defined (a.withFactors L)
  | .or c d => .or (c.withFactors L) (d.withFactors L)
  | .pred s x b a => .pred s x (b.withFactors L) (a.withFactors L)

/-- None of the names is a variable of the expression, free or bound. -/
def _root_.OSR.Expr.isFreeOf (S : List String) : Expr → Bool
  | .var n => !S.contains n
  | .int _ | .const _ | .nil => true
  | .app1 _ a | .head _ a | .fn _ a => a.isFreeOf S
  | .app2 _ a b | .pow a b | .cons a b => a.isFreeOf S && b.isFreeOf S
  | .bind _ x b a => !S.contains x && b.isFreeOf S && a.isFreeOf S

/-- `Expr.isFreeOf` for a condition. -/
def _root_.OSR.Condition.isFreeOf (S : List String) : Condition → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b => a.isFreeOf S && b.isFreeOf S
  | .int a | .nint a | .rat a | .nrat a | .defined a => a.isFreeOf S
  | .or c d => c.isFreeOf S && d.isFreeOf S
  | .pred _ x b a => !S.contains x && b.isFreeOf S && a.isFreeOf S

/-- Every function `f` read as `κ f` times its old reading, with the same domain. -/
def _root_.OSR.HeadInterpretation.scaleFunctions {α : Type} [Mul α] (E : HeadInterpretation α) (κ : String → α) : HeadInterpretation α :=
  { E with fn := fun f xs => κ f * E.fn f xs }

theorem scaleFunctions_one (E : HeadInterpretation ℂ) : E.scaleFunctions (fun _ => 1) = E := by
  simp only [HeadInterpretation.scaleFunctions, one_mul]

theorem admits_scaleFunctions {E : HeadInterpretation ℂ} {κ : String → ℂ} {hs : List HeadSemantics}
    (h : E.Admits HeadSemantics.complex hs) : (E.scaleFunctions κ).Admits HeadSemantics.complex hs := fun s hs m hm => by
  have := h s hs m hm
  cases m <;> exact this

theorem pair_mem_of_lookup_eq_some {β : Type} : ∀ {l : List (String × β)} {n : String} {b : β}, l.lookup n = some b → (n, b) ∈ l
  | [], _, _, h => by simp at h
  | q :: l, n, b, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      obtain rfl := eq_of_beq he
      obtain rfl := Option.some.inj h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (pair_mem_of_lookup_eq_some h)

theorem closed_withFactors (L : List (String × String)) (e : Expr) : (e.withFactors L).closed = e.closed := by
  induction e with
  | fn f a => simp only [Expr.withFactors]; split <;> simp
  | _ => simp_all [Expr.withFactors]

theorem variesWith_withFactors {L : List (String × String)} {V : List String} (hV : ∀ q ∈ L, q.2 ∉ V) (e : Expr) :
    (e.withFactors L).variesWith V = e.variesWith V := by
  have mem : ∀ {f c}, L.lookup f = some c → c ∉ V := fun {f c} h => hV (f, c) (pair_mem_of_lookup_eq_some h)
  have main : ∀ e : Expr, ∀ n ∈ V, n ∈ (e.withFactors L).varList ↔ n ∈ e.varList := by
    intro e
    induction e with
    | fn f a ih =>
      intro n hn
      simp only [Expr.withFactors]
      split
      · rename_i c hc
        simp only [Expr.varList, List.cons_append, List.nil_append, List.mem_cons, ih n hn, or_iff_right_iff_imp]
        rintro rfl; exact absurd hn (mem hc)
      · exact ih n hn
    | _ => intro n hn; simp_all [Expr.withFactors, Expr.varList]
  rw [Bool.eq_iff_iff]
  simp only [Expr.variesWith, List.any_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨n, h1, h2⟩ => ⟨n, (main e n h2).1 h1, h2⟩, fun ⟨n, h1, h2⟩ => ⟨n, (main e n h2).2 h1, h2⟩⟩

section

variable (E : HeadInterpretation ℂ) (κ : String → ℂ)

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E
local notation "J'" => FieldInterpretation.complex.withHeadInterpretation (HeadInterpretation.scaleFunctions E κ)
local notation "Q'" => PowerExtension.complexWithHeads (HeadInterpretation.scaleFunctions E κ)

/-- `ρ'` gives every factor its number, and every other variable the value from `ρ`. -/
structure GivesFactors (L : List (String × String)) (ρ ρ' : String → ℂ) : Prop where
  other : ∀ n, (∀ q ∈ L, q.2 ≠ n) → ρ' n = ρ n
  factor : ∀ f c, L.lookup f = some c → ρ' c = κ f
  one : ∀ f, L.lookup f = none → κ f = 1

variable {κ} in
theorem GivesFactors.update {L : List (String × String)} {ρ ρ' : String → ℂ} (h : GivesFactors κ L ρ ρ') {x : String}
    (hx : ∀ q ∈ L, q.2 ≠ x) (v : ℂ) : GivesFactors κ L (Function.update ρ x v) (Function.update ρ' x v) where
  other n hn := by
    by_cases hnx : n = x
    · subst hnx; simp
    · rw [Function.update_of_ne hnx, Function.update_of_ne hnx]; exact h.other n hn
  factor f c hc := by rw [Function.update_of_ne (hx (f, c) (pair_mem_of_lookup_eq_some hc))]; exact h.factor f c hc
  one := h.one

/-- `e` for the scaled functions means what `e'` means. -/
structure SameReading (L : List (String × String)) (ρ ρ' : String → ℂ) (e e' : Expr) : Prop where
  value : evalWithPowers J' Q' ρ e = evalWithPowers J Q ρ' e'
  arguments : evalArgumentsWithPowers J' Q' ρ e = evalArgumentsWithPowers J Q ρ' e'
  defined : DefinedWithPowers J' Q' ρ e = DefinedWithPowers J Q ρ' e'
  definedArguments : DefinedArgumentsWithPowers J' Q' ρ e = DefinedArgumentsWithPowers J Q ρ' e'
  hasValue : ∀ V, (∀ q ∈ L, q.2 ∉ V) → HasValueOffCuts J' Q' .complex V ρ e = HasValueOffCuts J Q .complex V ρ' e'
  haveValues : ∀ V, (∀ q ∈ L, q.2 ∉ V) → ArgumentsHaveValuesOffCuts J' Q' .complex V ρ e = ArgumentsHaveValuesOffCuts J Q .complex V ρ' e'
  value₁ : eval J' ρ e = eval J ρ' e'
  arguments₁ : evalArguments J' ρ e = evalArguments J ρ' e'
  defined₁ : Defined J' ρ e = Defined J ρ' e'
  definedArguments₁ : DefinedArguments J' ρ e = DefinedArguments J ρ' e'

/-- `SameReading` for a list of bodies. -/
structure SameBodies (ρ ρ' : String → ℂ) (x : String) (e e' : Expr) : Prop where
  bodies : evalBodies J' ρ x e = evalBodies J ρ' x e'
  functions : evalBodiesAsFunctions J' ρ x e = evalBodiesAsFunctions J ρ' x e'
  somewhere : DefinedSomewhere J' ρ x e = DefinedSomewhere J ρ' x e'
  functionsWithPowers : evalBodiesAsFunctionsWithPowers J' Q' ρ x e = evalBodiesAsFunctionsWithPowers J Q ρ' x e'
  somewhereWithPowers : DefinedSomewhereWithPowers J' Q' ρ x e = DefinedSomewhereWithPowers J Q ρ' x e'
  functionsOffCuts : evalBodiesOffCuts J' Q' .complex ρ x e = evalBodiesOffCuts J Q .complex ρ' x e'
  somewhereOffCuts : HaveValuesSomewhereOffCuts J' Q' .complex ρ x e = HaveValuesSomewhereOffCuts J Q .complex ρ' x e'

-- `rfl` closes the goals that `simp only` leaves in some of the cases.
set_option linter.unusedTactic false in
theorem sameReading_and_sameBodies {L : List (String × String)} (e : Expr) : e.isFreeOf (L.map (·.2)) = true →
    ∀ ρ ρ', GivesFactors κ L ρ ρ' → SameReading E κ L ρ ρ' e (e.withFactors L) ∧
      ∀ x, (∀ q ∈ L, q.2 ≠ x) → SameBodies E κ ρ ρ' x e (e.withFactors L) := by
  induction e with
  | var n =>
    intro h ρ ρ' hρ
    have hn : ρ' n = ρ n := hρ.other n fun q hq he => by
      simp only [Expr.isFreeOf, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      exact h (List.mem_map.2 ⟨q, hq, he⟩)
    refine ⟨?_, fun x hx => ?_⟩ <;> constructor <;> first | exact hn.symm | intros; rfl
  | int | const | nil => intro h ρ ρ' hρ; refine ⟨?_, fun x hx => ?_⟩ <;> constructor <;> intros <;> rfl
  | app1 o a ih =>
    intro h ρ ρ' hρ
    obtain ⟨a1, -⟩ := ih h ρ ρ' hρ
    refine ⟨?_, fun x hx => by constructor <;> rfl⟩
    constructor <;> first
      | (intro V hV
         have hv := variesWith_withFactors hV a
         cases o <;> simp only [Expr.withFactors, HasValueOffCuts, ArgumentsHaveValuesOffCuts, hv, a1.value, a1.hasValue V hV] <;> rfl)
      | (cases o <;> simp only [Expr.withFactors, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
           eval, evalArguments, Defined, DefinedArguments, a1.value, a1.defined, a1.value₁, a1.defined₁] <;> rfl)
  | app2 o a b iha ihb =>
    intro h ρ ρ' hρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨a1, -⟩ := iha h1 ρ ρ' hρ
    obtain ⟨b1, -⟩ := ihb h2 ρ ρ' hρ
    refine ⟨?_, fun x hx => by constructor <;> rfl⟩
    constructor <;> first
      | (intro V hV
         have hv := variesWith_withFactors hV a
         cases o <;> simp only [Expr.withFactors, HasValueOffCuts, ArgumentsHaveValuesOffCuts, hv, a1.value, b1.value, a1.hasValue V hV, b1.hasValue V hV] <;> rfl)
      | (cases o <;> simp only [Expr.withFactors, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
           eval, evalArguments, Defined, DefinedArguments, a1.value, a1.defined, a1.value₁, a1.defined₁, b1.value, b1.defined, b1.value₁,
           b1.defined₁] <;> rfl)
  | pow a b iha ihb =>
    intro h ρ ρ' hρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨a1, -⟩ := iha h1 ρ ρ' hρ
    obtain ⟨b1, -⟩ := ihb h2 ρ ρ' hρ
    refine ⟨?_, fun x hx => by constructor <;> rfl⟩
    constructor <;> first
      | (intro V hV
         have hv := variesWith_withFactors hV a
         simp only [Expr.withFactors, HasValueOffCuts, ArgumentsHaveValuesOffCuts, hv, closed_withFactors, a1.value, b1.value, a1.hasValue V hV,
           b1.hasValue V hV] <;> rfl)
      | (simp only [Expr.withFactors, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, closed_withFactors,
           eval, evalArguments, Defined, DefinedArguments, a1.value, a1.defined, a1.value₁, a1.defined₁, b1.value, b1.defined, b1.value₁,
           b1.defined₁] <;> rfl)
  | cons a b iha ihb =>
    intro h ρ ρ' hρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨a1, -⟩ := iha h1 ρ ρ' hρ
    obtain ⟨b1, b2⟩ := ihb h2 ρ ρ' hρ
    refine ⟨?_, fun x hx => ?_⟩
    · constructor <;> first
        | (intro V hV; simp only [Expr.withFactors, HasValueOffCuts, ArgumentsHaveValuesOffCuts, a1.hasValue V hV, b1.haveValues V hV])
        | simp only [Expr.withFactors, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
           eval, evalArguments, Defined, DefinedArguments, a1.value, a1.defined, a1.value₁, a1.defined₁, b1.arguments, b1.definedArguments,
           b1.arguments₁, b1.definedArguments₁]
    · have a2 := fun v => (iha h1 _ _ (hρ.update hx v)).1
      have b2 := b2 x hx
      have a3 := fun v => (a2 v).hasValue [x] fun q hq h => hx q hq (List.mem_singleton.1 h)
      constructor <;> simp only [evalBodiesOffCuts, HaveValuesSomewhereOffCuts, a3, b2.functionsOffCuts, b2.somewhereOffCuts, Expr.withFactors, evalBodies, evalBodiesAsFunctions, DefinedSomewhere, evalBodiesAsFunctionsWithPowers,
        DefinedSomewhereWithPowers, (a2 _).value, (a2 _).defined, (a2 _).value₁, (a2 _).defined₁, b2.bodies, b2.functions, b2.somewhere,
        b2.functionsWithPowers, b2.somewhereWithPowers]
  | head s a ih =>
    intro h ρ ρ' hρ
    obtain ⟨a1, -⟩ := ih h ρ ρ' hρ
    refine ⟨?_, fun x hx => by constructor <;> rfl⟩
    constructor <;> first
      | (intro V hV; simp only [Expr.withFactors, HasValueOffCuts, ArgumentsHaveValuesOffCuts, a1.arguments, a1.haveValues V hV] <;> rfl)
      | (simp only [Expr.withFactors, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
           eval, evalArguments, Defined, DefinedArguments, a1.arguments, a1.definedArguments, a1.arguments₁, a1.definedArguments₁] <;> rfl)
  | bind s x b a ihb iha =>
    intro h ρ ρ' hρ
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.1 h1
    obtain ⟨a1, -⟩ := iha h2 ρ ρ' hρ
    have b2 := (ihb h1 ρ ρ' hρ).2 x fun q hq he => by
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h0
      exact h0 (List.mem_map.2 ⟨q, hq, he⟩)
    refine ⟨?_, fun x hx => by constructor <;> rfl⟩
    constructor <;> first
      | (intro V hV; simp only [Expr.withFactors, HasValueOffCuts, ArgumentsHaveValuesOffCuts, a1.arguments, a1.haveValues V hV, b2.somewhere,
           b2.functions] <;> rfl)
      | (simp only [Expr.withFactors, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
           eval, evalArguments, Defined, DefinedArguments, a1.arguments, a1.definedArguments, a1.arguments₁, a1.definedArguments₁, b2.bodies,
           b2.functions, b2.somewhere] <;> rfl)
  | fn f a ih =>
    intro h ρ ρ' hρ
    obtain ⟨a1, -⟩ := ih h ρ ρ' hρ
    have hf : ∀ xs, (J').ext.fn f xs = κ f * E.fn f xs := fun _ => rfl
    simp only [Expr.withFactors]
    split
    · rename_i c hc
      have hk := hρ.factor f c hc
      refine ⟨?_, fun x hx => by constructor <;> rfl⟩
      constructor <;> first
        | (intro V hV; simp only [HasValueOffCuts, ArgumentsHaveValuesOffCuts, a1.arguments, a1.haveValues V hV, true_and] <;> rfl)
        | (simp only [evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, true_and, hf, hk,
             eval, evalArguments, Defined, DefinedArguments, a1.arguments, a1.definedArguments, a1.arguments₁, a1.definedArguments₁] <;> rfl)
    · rename_i hc
      refine ⟨?_, fun x hx => by constructor <;> rfl⟩
      constructor <;> first
        | (intro V hV; simp only [HasValueOffCuts, ArgumentsHaveValuesOffCuts, a1.arguments, a1.haveValues V hV] <;> rfl)
        | (simp only [evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, hf, hρ.one f hc, one_mul,
             eval, evalArguments, Defined, DefinedArguments, a1.arguments, a1.definedArguments, a1.arguments₁, a1.definedArguments₁] <;> rfl)

end

end OSR.FractionalPower
