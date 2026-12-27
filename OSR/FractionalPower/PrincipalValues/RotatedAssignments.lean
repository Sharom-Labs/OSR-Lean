module

public import OSR.FractionalPower.PrincipalValues.CoveredCuts
public import OSR.FractionalPower.PrincipalValues.RotatedParameters

@[expose] public section

/-!
# The rotated parameters, and the exponents

The assignment with rotated parameters (`rotateParameters`), what a base has to do for it, and the exponents as weights.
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
    ∀ (p : Expr) {q : Weight × ℤ}, p.exponent? ex = some q → q.2 ≠ 0 ∧ evalWithPowers J Q ρ p = q.1.val σ / q.2 := by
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

end

end OSR.FractionalPower
