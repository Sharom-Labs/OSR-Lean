module

public import OSR.Heads.Derivative
public import OSR.Heads.Polynomial
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

/-!
# The derivative of a polynomial, and polynomials in `xⁿ`
-/

namespace OSR.Toolkit

open OSR OSR.Heads Polynomial Filter Topology

section
variable {α : Type} [Field α] {f : PartialFunction α}

/-- `P(xⁿ)` is a polynomial. -/
theorem isPolynomialFunction_comp_pow (hf : IsPolynomialFunction f) (n : ℕ) :
    IsPolynomialFunction (⟨fun v => f.val (v ^ (n : ℤ)), fun v => f.dom (v ^ (n : ℤ))⟩ : PartialFunction α) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨expand α n p, fun v => ⟨(hp _).1, by rw [expand_eval, ← zpow_natCast]; exact (hp _).2⟩⟩

/-- A polynomial with the domain left out. -/
theorem IsPolynomialFunction.everywhere (hf : IsPolynomialFunction f) : IsPolynomialFunction (⟨f.val, fun _ => True⟩ : PartialFunction α) :=
  ⟨hf.choose, fun v => ⟨trivial, (hf.choose_spec v).2⟩⟩

end

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {E : HeadInterpretation 𝕜} {f : PartialFunction 𝕜}

/-- The head `D[u, x]` has the value of a known derivative. -/
theorem derivative_value (hD : E.GivesMeaning derivative.sym derivativeMeaning) (hf : ∀ v, f.dom v) {D t : 𝕜}
    (h : HasDerivAt f.val D t) :
    E.bindDefined derivative.sym [f] [t] ∧ E.bind derivative.sym [f.val] [t] = D :=
  ⟨(hD.2 _ _).2 ⟨.of_forall hf, h.differentiableAt⟩, (hD.1 _ _).trans h.deriv⟩

/-- A polynomial has a derivative at every point, the value of the head `D[u, x]`. -/
theorem polynomial_derivative (hD : E.GivesMeaning derivative.sym derivativeMeaning) (hf : IsPolynomialFunction f) (t : 𝕜) :
    ∃ D : 𝕜, (E.bindDefined derivative.sym [f] [t] ∧ E.bind derivative.sym [f.val] [t] = D) ∧
      HasDerivAt f.val D t := by
  obtain ⟨p, hp⟩ := hf
  have e : f.val = fun v => p.eval v := funext fun v => (hp v).2
  have h : HasDerivAt f.val (p.derivative.eval t) t := e ▸ p.hasDerivAt t
  exact ⟨_, derivative_value hD (fun v => (hp v).1) h, h⟩

end OSR.Toolkit
