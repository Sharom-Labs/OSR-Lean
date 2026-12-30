module

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Logic.Relation
import OSR.RubiExtension.Chapter03.Section03_04.QuadraticChartDomains

@[expose] public section

/-! # Monomial dispatch on the square-root work lattice -/

namespace OSR.RubiExtension.Logarithms

/-- Q1 steps in the direction in which the Rubi rules are written. -/
inductive WorkOrderStep : ℤ → ℤ → Prop
  | lower {m : ℤ} (h : 1 < m) : WorkOrderStep m (m-2)
  | raise {m : ℤ} (h : m < -1) : WorkOrderStep m (m+2)

/-- Even orders terminate at the even base; odd orders terminate at the
reciprocal or first-order base according to their sign. -/
def workOrderBase (m : ℤ) : ℤ :=
  if m % 2 = 0 then 0 else if m < 0 then -1 else 1

theorem lower_preserves_base {m : ℤ} (h : 1 < m) :
    workOrderBase (m-2) = workOrderBase m := by
  unfold workOrderBase
  have e : (m-2) % 2 = m % 2 := by omega
  rw [e]
  simp [show ¬ m < 0 by omega, show ¬ m-2 < 0 by omega]

theorem raise_preserves_base {m : ℤ} (h : m < -1) :
    workOrderBase (m+2) = workOrderBase m := by
  unfold workOrderBase
  have e : (m+2) % 2 = m % 2 := by omega
  rw [e]
  by_cases hm : m % 2 = 0
  · simp [hm]
  · simp [hm, show m < 0 by omega, show m+2 < 0 by omega]

/-- Each integer monomial order in the work shape reaches its base in
finitely many log-preserving reductions. The other child is always bare. -/
theorem work_order_reaches_base (m : ℤ) : Relation.ReflTransGen WorkOrderStep m (workOrderBase m) := by
  rcases monomial_dispatch m with ⟨hm, hd⟩ | ⟨hm, hd⟩ | hm | hm | hm
  · have h := work_order_reaches_base (m-2)
    rw [lower_preserves_base hm] at h
    exact h.head (.lower hm)
  · have h := work_order_reaches_base (m+2)
    rw [raise_preserves_base hm] at h
    exact h.head (.raise hm)
  · subst m; exact Relation.ReflTransGen.refl
  · subst m; exact Relation.ReflTransGen.refl
  · subst m; exact Relation.ReflTransGen.refl
termination_by monomialDistance m

/-- Together with `work_lower_denominator_ne_zero`, this proves that neither
Q1 orientation meets a zero selector divisor at the work radical order. -/
theorem work_raise_denominator_ne_zero {K : Type} [Field K] [CharZero K]
    {f : K} (hf : f ≠ 0) {m : ℤ} (hm : m < -1) : ((m : K)+1)*f ≠ 0 := by
  have e : (m : K)+1 ≠ 0 := by exact_mod_cast (show m+1 ≠ 0 by omega)
  exact mul_ne_zero e hf

end OSR.RubiExtension.Logarithms
