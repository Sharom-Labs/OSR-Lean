module

public import OSR.FractionalPower.PrincipalValues.CoveredCuts
public import OSR.FractionalPower.PrincipalValues.VaryingPowers
public import OSR.Heads.OffCutComplex

@[expose] public section

/-!
# The cuts that a rule leaves out, as conditions

With principal values a rule claims nothing where the varying base of a root or a power in the integrand is on its cut, or
the varying argument of an inverse function on one of its cuts (`UnaryOperation.cutTerms`).
`CalculusRule.cutConditions` computes these exclusions, and the exporter prints them as conditions
`osr1#off_cut_complex(λx. base)`.  `hasValueOffCuts_of_cutConditions` says that none is missing.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus

/-- A base that has to stay off the cut, or else the exponent (if there is one here) is an integer. -/
structure VaryingCut where
  base : Expr
  integerExponent : Option Expr := none
  deriving DecidableEq

/-- What a root or power leaves out, where the terms `ints` are integers and the terms `nonints` are not. -/
def _root_.OSR.Expr.varyingCut? (ints nonints : List Expr) : Expr → Option VaryingCut
  | .app2 .root a _ => some ⟨a, none⟩
  | .pow a p =>
    if p.isIntegerIf ints then none
    else if p.isNonIntegerFraction || p.isOneOf nonints then some ⟨a, none⟩
    else some ⟨a, some p⟩
  | _ => none

/-- What a root, a power, or an inverse function leaves out. -/
def _root_.OSR.Expr.varyingCutsHere (ints nonints : List Expr) : Expr → List VaryingCut
  | .app1 o a => (o.cutTerms a).map (⟨·, none⟩)
  | q => (q.varyingCut? ints nonints).toList

/-- The exclusion as a condition. -/
def VaryingCut.condition (x : String) (c : VaryingCut) : Condition :=
  match c.integerExponent with
  | none => .offCutComplex c.base x
  | some p => .or (.int p) (.offCutComplex c.base x)

/-- The terms that the conditions make integers, and those that they make no integers. -/
def _root_.OSR.Calculus.CalculusRule.integerTerms (r : CalculusRule) : List Expr × List Expr :=
  (r.conditions.filterMap fun | .int e => some e | _ => none, r.conditions.filterMap fun | .nint e => some e | _ => none)

/-- What the integrand leaves out, without duplicates. -/
def _root_.OSR.Calculus.CalculusRule.varyingCuts (r : CalculusRule) : List VaryingCut :=
  ((r.body.varyingPowers r.varyingVariables).flatMap (Expr.varyingCutsHere r.integerTerms.1 r.integerTerms.2)).eraseDups

/-- The conditions for the cuts that the rule leaves out: those of the integrand, and `CalculusRule.offCutComplex`.  If the
base alone is in the list, the condition with an exponent says nothing new. -/
def _root_.OSR.Calculus.CalculusRule.cutConditions (r : CalculusRule) : List Condition :=
  let always := (r.offCutComplex ++ r.varyingCuts.filterMap fun c => if c.integerExponent = none then some c.base else none).eraseDups
  always.map (.offCutComplex · r.x) ++
    (r.varyingCuts.filter fun c => decide (c.integerExponent ≠ none) && !always.contains c.base).map (VaryingCut.condition r.x)

section

variable {E : HeadInterpretation ℂ} {ρ : String → ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

variable (E ρ) in
/-- The exclusion holds at a point. -/
def VaryingCut.Holds (c : VaryingCut) : Prop :=
  (∃ p, c.integerExponent = some p ∧ ∃ k : ℤ, evalWithPowers J Q ρ p = k) ∨ evalWithPowers J Q ρ c.base ∈ Complex.slitPlane

/-- A root, power, or inverse function in an expression with a value has a value. -/
theorem hasValueOffCuts_of_mem_varyingPowers {varying : List String} {q : Expr} (e : Expr) :
    q ∈ e.varyingPowers varying → (HasValueOffCuts J Q .complex [] ρ e → HasValueOffCuts J Q .complex [] ρ q) ∧
      (ArgumentsHaveValuesOffCuts J Q .complex [] ρ e → HasValueOffCuts J Q .complex [] ρ q) := by
  induction e with
  | var | int | const | nil => intro h; simp [Expr.varyingPowers] at h
  | app1 o a ih =>
    refine fun h => ⟨fun hd => ?_, fun hd => by simp [ArgumentsHaveValuesOffCuts] at hd⟩
    rcases List.mem_append.1 h with h | h
    · split at h
      · exact List.mem_singleton.1 h ▸ hd
      · cases h
    · refine (ih h).1 ?_
      cases o <;> simp only [HasValueOffCuts] at hd <;> first | exact hd | exact hd.1
  | app2 o a b iha ihb =>
    refine fun h => ⟨fun hd => ?_, fun hd => by simp [ArgumentsHaveValuesOffCuts] at hd⟩
    have hab : HasValueOffCuts J Q .complex [] ρ a ∧ HasValueOffCuts J Q .complex [] ρ b := by
      cases o <;> simp only [HasValueOffCuts] at hd <;> first | exact hd | exact ⟨hd.1, hd.2.1⟩
    rcases List.mem_append.1 h with h | h
    · have h : (o = .root ∧ a.variesWith varying = true) ∧ q = .app2 .root a b := by simpa using h
      obtain ⟨⟨rfl, -⟩, rfl⟩ := h
      exact hd
    · exact (List.mem_append.1 h).elim (fun h => (iha h).1 hab.1) fun h => (ihb h).1 hab.2
  | pow a p iha ihp =>
    refine fun h => ⟨fun hd => ?_, fun hd => by simp [ArgumentsHaveValuesOffCuts] at hd⟩
    have hab := hd
    simp only [HasValueOffCuts] at hab
    rcases List.mem_append.1 h with h | h
    · split at h
      · exact List.mem_singleton.1 h ▸ hd
      · cases h
    · exact (List.mem_append.1 h).elim (fun h => (iha h).1 hab.1) fun h => (ihp h).1 hab.2.1
  | cons a b iha ihb =>
    refine fun h => ⟨fun hd => by simp [HasValueOffCuts] at hd, fun hd => ?_⟩
    simp only [ArgumentsHaveValuesOffCuts] at hd
    exact (List.mem_append.1 h).elim (fun h => (iha h).1 hd.1) fun h => (ihb h).2 hd.2
  | head s a ih | fn s a ih =>
    exact fun h => ⟨fun hd => (ih h).2 (by simp only [HasValueOffCuts] at hd; exact hd.1), fun hd => by simp [ArgumentsHaveValuesOffCuts] at hd⟩
  | bind s x b a _ ih =>
    exact fun h => ⟨fun hd => (ih h).2 (by simp only [HasValueOffCuts] at hd; exact hd.1), fun hd => by simp [ArgumentsHaveValuesOffCuts] at hd⟩

/-- **No exclusion is missing.**  Where the integrand has a value and the exclusions hold, its varying bases are off their cuts. -/
theorem hasValueOffCuts_of_cutConditions {r : CalculusRule} (h : HasValueOffCuts J Q .complex [] ρ r.body)
    (hints : ∀ p ∈ r.integerTerms.1, ∃ k : ℤ, evalWithPowers J Q ρ p = k) (hc : ∀ c ∈ r.varyingCuts, c.Holds E ρ) :
    HasValueOffCuts J Q .complex r.varyingVariables ρ r.body := by
  refine (hasValueOffCuts_iff (PrincipalValueLaws.complexWithHeads E)).2 ⟨h, fun q hq => ?_⟩
  have hv := (hasValueOffCuts_of_mem_varyingPowers _ hq).1 h
  have h0 : ∀ a : Expr, a.variesWith [] = false := fun a => by simp [Expr.variesWith]
  have key' : ∀ c ∈ q.varyingCutsHere r.integerTerms.1 r.integerTerms.2, c.Holds E ρ := fun c hqc =>
    hc c (List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨q, hq, hqc⟩))
  by_cases hf : ∃ o a, q = .app1 o a
  · obtain ⟨o, a, rfl⟩ := hf
    exact isOffFunctionCut_iff_cutTerms.2 fun q hq =>
      (key' ⟨q, none⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)).resolve_left fun ⟨_, h, _⟩ => by cases h
  have key : ∀ c, q.varyingCut? r.integerTerms.1 r.integerTerms.2 = some c → c.Holds E ρ := fun c hqc => key' c (by
    unfold Expr.varyingCutsHere
    split
    · exact absurd ⟨_, _, rfl⟩ hf
    · simp [hqc])
  have integer : ∀ {a p : Expr}, HasValueOffCuts J Q .complex [] ρ (.pow a p) → (∃ k : ℤ, evalWithPowers J Q ρ p = k) →
      IsOffCut J Q ρ (.pow a p) := fun {a p} hv hk => by
    simp only [HasValueOffCuts, h0] at hv
    exact hv.2.2.imp id fun h0 => .inr ⟨h0, hk⟩
  unfold Expr.varyingCut? at key
  split at key
  · rename_i a b
    have h1 := (key _ rfl).resolve_left fun ⟨_, h, _⟩ => by cases h
    simp only [HasValueOffCuts, h0] at hv
    exact ⟨hv.2.2, .inl h1⟩
  · rename_i a p
    split at key
    · rename_i hp
      exact integer hv (integer_of_isIntegerIf hints p hp)
    · split at key
      · exact .inr (.inl ((key _ rfl).resolve_left fun ⟨_, h, _⟩ => by cases h))
      · rcases key _ rfl with ⟨_, h, hk⟩ | h1
        · cases h
          exact integer hv hk
        · exact .inr (.inl h1)
  · unfold IsOffCut
    split
    · rename_i h _
      exact (h _ _ rfl).elim
    · rename_i h
      exact (h _ _ rfl).elim
    · exact absurd ⟨_, _, rfl⟩ hf
    · trivial

end

end OSR.FractionalPower
