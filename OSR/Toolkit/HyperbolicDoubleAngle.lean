module

public import OSR.Toolkit.ExpressionAbbreviations
public import OSR.Toolkit.WeightedRecurrence

@[expose] public section
noncomputable section

/-! # Products of powers of hyperbolic functions as powers at the double angle. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- Integer powers preserve the double-angle identity, including at a zero
of either factor for the nonnegative exponents admitted by the source. -/
theorem zpow_mul_zpow_eq_double_angle_zpow (S C D : K) (n : ℤ) (angle : D=2*S*C)
    (hs : n<0 → S≠0) (hc : n<0 → C≠0) :
    (n<0 → D≠0) ∧ S^n*C^n=((2:K)^n)⁻¹*D^n := by
  subst D
  refine ⟨fun neg => mul_ne_zero (mul_ne_zero two_ne_zero (hs neg)) (hc neg),?_⟩
  rw [mul_zpow,mul_zpow]
  field_simp [zpow_ne_zero n (two_ne_zero : (2:K)≠0)]

end

section
open OSR OSR.Calculus OSR.Toolkit

abbrev conditionWEqualsV := Condition.eq (variableExpression "w") (variableExpression "v")

abbrev uTimesProductOfHyperbolicPowers (f : Expr → Expr) := productExpression (productExpression (variableExpression "u") (powerExpression (f (variableExpression "v")) (variableExpression "p"))) (powerExpression (f (variableExpression "w")) (variableExpression "q"))

abbrev uTimesPowerOfHyperbolicOfDoubleAngle (f : Expr → Expr) := productExpression (variableExpression "u") (powerExpression (f (variableExpression "v")) (sumExpression (variableExpression "p") (variableExpression "q")))

abbrev reciprocalOfTwoPowerP := productExpression (.int 1) (powerExpression (powerExpression (.int 2) (variableExpression "p")) (.int (-1)))

end

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K]

/-- At each input point, negative powers require a nonzero base. -/
theorem zpow_mul_zpow_eq_and_base_ne_zero (y : K) (p q : ℤ)
    (hp : p < 0 → y ≠ 0) (hq : q < 0 → y ≠ 0) :
    (p+q < 0 → y ≠ 0) ∧ y^p*y^q = y^(p+q) := by
  by_cases zero : y=0
  · have pn : 0≤p := by by_contra! h; exact hp h zero
    have qn : 0≤q := by by_contra! h; exact hq h zero
    refine ⟨by omega,?_⟩
    lift p to ℕ using pn with i
    lift q to ℕ using qn with j
    rw [← Nat.cast_add,zpow_natCast,zpow_natCast,zpow_natCast,_root_.pow_add]
  · exact ⟨fun _ => zero,(zpow_add₀ zero ..).symm⟩

theorem weightedRecurrenceStep_hyperbolic_double_angle (I : FieldInterpretation K) (f : Expr → Expr) (fn : K → K) (dom : K → Prop)
    (val : ∀ (e : String → K) (a : Expr), eval I e (f a)=fn (eval I e a))
    (ok : ∀ (e : String → K) (a : Expr), Defined I e (f a) ↔ Defined I e a ∧ dom (eval I e a)) :
    WeightedRecurrenceStep I [conditionWEqualsV] (uTimesProductOfHyperbolicPowers f) (uTimesPowerOfHyperbolicOfDoubleAngle f) (.int 1) := by
  intro env guards z weight src
  have eq := guards conditionWEqualsV (by simp)
  simp [Condition.Holds,Defined,eval] at eq
  rcases hp : I.toInt? (env "p") with _|p
  · simp [Defined,eval,assignmentWithUAndX,hp] at src
  rcases hq : I.toInt? (env "q") with _|q
  · simp [Defined,eval,assignmentWithUAndX,hq] at src
  have hs : I.toInt? (env "p"+env "q")=some (p+q) := (I.toInt?_eq _ _).2 (by
    rw [(I.toInt?_eq _ _).1 hp,(I.toInt?_eq _ _).1 hq];simp)
  simp [Defined,eval,assignmentWithUAndX,ok,val,hp,hq,eq,and_assoc] at src
  obtain ⟨neg,law⟩ := zpow_mul_zpow_eq_and_base_ne_zero (fn (env "v")) p q src.2.1 src.2.2.2
  simpa [Defined,eval,assignmentWithUAndX,ok,val,hp,hq,hs,eq,mul_assoc,law] using
    (show dom (env "v") ∧ (p+q<0 → fn (env "v")≠0) from ⟨src.1,neg⟩)

end

end OSR.Toolkit
