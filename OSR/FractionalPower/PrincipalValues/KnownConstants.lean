module

public import OSR.FractionalPower.PrincipalValues.CoveredCuts
public import OSR.FractionalPower.PrincipalValues.FactorsOfConstants

@[expose] public section

/-!
# What the conditions say about constants

A condition can say that an exponent is an integer (`Condition.int`) or not (`Condition.nint`), or that a base is positive or negative
(`Condition.gt`).  Then the power of a negative base is no question.  `Expr.isPositiveIn` finds a base up to its sign and the order of its
factors: `0 < b/a` is known where a condition is `0 > -a/b`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus

/-- Expressions that are integers if `e` is: `n` for `(n - 1) / 2`. -/
def _root_.OSR.Expr.integerConsequences : Expr → List Expr
  | .app1 .neg a => .app1 .neg a :: a.integerConsequences
  | .app2 .mul a (.pow (.int n) (.int (-1))) =>
    .app2 .mul a (.pow (.int n) (.int (-1))) :: if n = 0 then [] else a.integerConsequences
  | .app2 .div a (.int n) => .app2 .div a (.int n) :: if n = 0 then [] else a.integerConsequences
  | .app2 .add a b => .app2 .add a b ::
    if b.isIntegerIf [] then a.integerConsequences else if a.isIntegerIf [] then b.integerConsequences else []
  | .app2 .sub a b => .app2 .sub a b :: if b.isIntegerIf [] then a.integerConsequences else []
  | e => [e]

/-- The expressions that a condition of the list makes integers. -/
def integersIn (cs : List Condition) : List Expr := cs.flatMap fun
  | .int a => a.integerConsequences
  | _ => []

/-- The expressions of which a condition of the list says that they are not integers. -/
def nonIntegersIn (cs : List Condition) : List Expr := cs.filterMap fun
  | .nint a => some a
  | _ => none

/-- The expressions that a condition of the list makes positive (`true`) or negative (`false`). -/
def signsIn (cs : List Condition) : List (Bool × Expr) := cs.filterMap fun
  | .gt a (.int 0) => some (true, a)
  | .gt (.int 0) a => some (false, a)
  | _ => none

/-- A condition of the list makes `a` positive. -/
def _root_.OSR.Expr.isPositiveIn (cs : List Condition) (a : Expr) : Bool :=
  (signsIn cs).any fun q => decide (a.signFrom? q.2 q.1 = some true)

/-- A positive number, written with positive integers and `π`. -/
def _root_.OSR.Expr.isPositiveNumber : Expr → Bool
  | .int k => decide (0 < k)
  | .const .pi => true
  | .app2 .add a b | .app2 .mul a b | .app2 .div a b => a.isPositiveNumber && b.isPositiveNumber
  | .pow a (.int _) => a.isPositiveNumber
  | _ => false

/-- The square root of `a` is an integer by a condition of the list, so `a` is a square. -/
def _root_.OSR.Expr.isSquareIn (cs : List Condition) (a : Expr) : Bool := (Expr.app2 .root a (.int 2)).isOneOf (integersIn cs)

/-- `a` is off the cut whatever the parameters are, by its form or by a condition. -/
def _root_.OSR.Expr.isKnownOffCut (cs : List Condition) (a : Expr) : Bool :=
  a.isPositiveNumber || a.isPositiveIn cs || a.isSquareIn cs

section

variable {E : HeadInterpretation ℂ} {ρ : String → ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

variable {cs : List Condition}

theorem integer_of_mem_integerConsequences (e : Expr) : (∃ k : ℤ, evalWithPowers J Q ρ e = k) →
    ∀ a ∈ e.integerConsequences, ∃ k : ℤ, evalWithPowers J Q ρ a = k := by
  have two : ∀ {a : Expr}, a.isIntegerIf [] = true → ∃ k : ℤ, evalWithPowers J Q ρ a = k := fun h =>
    integer_of_isIntegerIf (fun _ hp => absurd hp List.not_mem_nil) _ h
  fun_induction Expr.integerConsequences e with
  | case1 a ih =>
    rintro ⟨k, hk⟩ c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨k, hk⟩
    · refine ih ⟨-k, ?_⟩ c hc
      simp only [evalWithPowers] at hk; push_cast; rw [← hk, neg_neg]
  | case2 a n ih =>
    rintro ⟨k, hk⟩ c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨k, hk⟩
    split at hc
    · cases hc
    · rename_i hn
      refine ih ⟨k * n, ?_⟩ c hc
      change evalWithPowers J Q ρ a * ((n : ℂ) ^ (((-1 : ℤ)) : ℂ)) = k at hk
      rw [Complex.cpow_intCast, zpow_neg_one] at hk
      push_cast
      rw [← hk, inv_mul_cancel_right₀ (Int.cast_ne_zero.2 hn)]
  | case3 a n ih =>
    rintro ⟨k, hk⟩ c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨k, hk⟩
    split at hc
    · cases hc
    · rename_i hn
      refine ih ⟨k * n, ?_⟩ c hc
      simp only [evalWithPowers] at hk
      push_cast
      rw [← hk, div_mul_cancel₀ _ (Int.cast_ne_zero.2 hn)]
  | case4 a b iha ihb =>
    rintro ⟨k, hk⟩ c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨k, hk⟩
    simp only [evalWithPowers] at hk
    split at hc
    · rename_i h
      obtain ⟨m, hm⟩ := two h
      exact iha ⟨k - m, by push_cast; rw [← hk, hm, add_sub_cancel_right]⟩ c hc
    · split at hc
      · rename_i h
        obtain ⟨m, hm⟩ := two h
        exact ihb ⟨k - m, by push_cast; rw [← hk, hm, add_sub_cancel_left]⟩ c hc
      · cases hc
  | case5 a b ih =>
    rintro ⟨k, hk⟩ c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨k, hk⟩
    simp only [evalWithPowers] at hk
    split at hc
    · rename_i h
      obtain ⟨m, hm⟩ := two h
      exact ih ⟨k + m, by push_cast; rw [← hk, hm, sub_add_cancel]⟩ c hc
    · cases hc
  | case6 =>
    intro h c hc
    obtain rfl := List.mem_singleton.1 hc
    exact h

theorem integer_of_mem_integersIn {V : PrincipalDomain ℂ} (hC : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues J Q V ρ c) :
    ∀ e ∈ integersIn cs, ∃ k : ℤ, evalWithPowers J Q ρ e = k := fun e he => by
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 he
  split at h
  · obtain ⟨-, k, hk⟩ := hC _ hc
    exact integer_of_mem_integerConsequences _ ⟨k, (FieldInterpretation.toInt?_eq _ _ _).1 hk⟩ e h
  · cases h

theorem not_integer_of_mem_nonIntegersIn {V : PrincipalDomain ℂ} (hC : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues J Q V ρ c) :
    ∀ e ∈ nonIntegersIn cs, ¬ ∃ k : ℤ, evalWithPowers J Q ρ e = k := fun e he => by
  obtain ⟨c, hc, h⟩ := List.mem_filterMap.1 he
  split at h
  · obtain rfl := Option.some.inj h
    exact fun ⟨k, hk⟩ => (hC _ hc).2 ⟨k, (FieldInterpretation.toInt?_eq _ _ _).2 hk⟩
  · cases h

theorem hasSign_of_mem_signsIn {V : PrincipalDomain ℂ} (hC : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues J Q V ρ c) :
    ∀ q ∈ signsIn cs, HasSign q.1 (evalWithPowers J Q ρ q.2) := fun q hq => by
  have h0 : evalWithPowers J Q ρ (.int 0) = 0 := by simp [evalWithPowers]
  obtain ⟨c, hc, h⟩ := List.mem_filterMap.1 hq
  split at h
  · obtain rfl := Option.some.inj h
    obtain ⟨-, -, h⟩ := hC _ hc
    rw [h0] at h
    obtain ⟨-, h1, h2⟩ : (0 : ℂ).im = 0 ∧ (evalWithPowers J Q ρ _).im = 0 ∧ (0 : ℂ).re < (evalWithPowers J Q ρ _).re := h
    exact ⟨_, h2, Complex.ext (by simp) (by simpa using h1)⟩
  · obtain rfl := Option.some.inj h
    obtain ⟨-, -, h⟩ := hC _ hc
    rw [h0] at h
    obtain ⟨h1, -, h2⟩ : (evalWithPowers J Q ρ _).im = 0 ∧ (0 : ℂ).im = 0 ∧ (evalWithPowers J Q ρ _).re < (0 : ℂ).re := h
    exact ⟨_, neg_pos.2 h2, Complex.ext (by simp) (by simpa using h1)⟩
  · cases h

theorem exists_pos_of_isPositiveNumber : ∀ {a : Expr}, a.isPositiveNumber = true → ∃ r : ℝ, 0 < r ∧ evalWithPowers J Q ρ a = r
  | .int k, h => ⟨k, by exact_mod_cast of_decide_eq_true h, by simp [evalWithPowers]⟩
  | .const .pi, _ => ⟨Real.pi, Real.pi_pos, rfl⟩
  | .app2 .add a b, h | .app2 .mul a b, h | .app2 .div a b, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
    obtain ⟨r, hr, e1⟩ := exists_pos_of_isPositiveNumber h1
    obtain ⟨s, hs, e2⟩ := exists_pos_of_isPositiveNumber h2
    simp only [evalWithPowers, e1, e2]
    first
      | exact ⟨r + s, by positivity, by push_cast; rfl⟩
      | exact ⟨r * s, by positivity, by push_cast; rfl⟩
      | exact ⟨r / s, by positivity, by push_cast; rfl⟩
  | .pow a (.int k), h => by
    obtain ⟨r, hr, e1⟩ := exists_pos_of_isPositiveNumber (a := a) h
    refine ⟨r ^ k, by positivity, ?_⟩
    change evalWithPowers J Q ρ a ^ (k : ℂ) = _
    rw [e1, Complex.cpow_intCast]; push_cast; rfl

/-- A base known to be off the cut is 0 or off the cut. -/
theorem eq_zero_or_mem_slitPlane_of_isKnownOffCut {V : PrincipalDomain ℂ} (hC : ∀ c ∈ cs, ConditionHoldsWithPrincipalValues J Q V ρ c) {a : Expr}
    (h : a.isKnownOffCut cs = true) : evalWithPowers J Q ρ a = 0 ∨ evalWithPowers J Q ρ a ∈ Complex.slitPlane := by
  simp only [Expr.isKnownOffCut, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · obtain ⟨r, hr, e⟩ := exists_pos_of_isPositiveNumber (E := E) (ρ := ρ) h
    exact .inr (e ▸ Complex.ofReal_mem_slitPlane.2 hr)
  · obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
    obtain ⟨r, hr, e⟩ := hasSign_of_signFrom? (of_decide_eq_true h) (hasSign_of_mem_signsIn hC q hq)
    exact .inr (by rw [e]; exact Complex.ofReal_mem_slitPlane.2 hr)
  · obtain ⟨k, hk⟩ := integer_of_mem_integersIn hC _ (mem_of_isOneOf h)
    have hs : evalWithPowers J Q ρ a = (k : ℂ) ^ 2 := by
      rw [← hk]
      have h2 : evalWithPowers J Q ρ (.int 2) = 2 := by simp [evalWithPowers]
      change _ = (evalWithPowers J Q ρ a ^ (evalWithPowers J Q ρ (.int 2))⁻¹) ^ 2
      rw [h2]; exact (Complex.cpow_nat_inv_pow _ two_ne_zero).symm
    by_cases h0 : k = 0
    · exact .inl (by rw [hs, h0]; simp)
    · refine .inr ?_
      rw [hs]
      have : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      exact_mod_cast Complex.ofReal_mem_slitPlane.2 this

end

end OSR.FractionalPower
