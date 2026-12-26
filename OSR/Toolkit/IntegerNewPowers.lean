module

public import OSR.Toolkit.LocallyConstantBases

@[expose] public section

/-! # Integer powers of new bases in an integration rule

When a new base is nonzero, an integer exponent provides the power needed by the
locally constant factor argument without a restriction to a slit plane.
-/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Filter Topology

/-- The new bases have their powers wherever the integrand is defined if they are
nonzero there and their exponents are integers. Neither the bases nor the integrand
have to take values in the slit plane for this step. -/
theorem restrictedIntegrandHasValueAndPowers_of_integer_exponents
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {cs : List Condition} {F : Expr} {zs : List (Expr × Expr)}
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F) →
      ∀ z ∈ zs, exprValue I P (Function.update env "x" t) z.1 ≠ 0 ∧
        ∃ k, I.toInt? (exprValue I P (Function.update env "x" t) z.2) = some k) :
    RestrictedIntegrandHasValueAndPowers I P cs F F zs := by
  intro env hc t hF
  refine ⟨hF, rfl, fun z hz => ?_⟩
  exact L.pow.defined_of_toInt?_of_ne_zero (h env hc t hF z hz).1 (h env hc t hF z hz).2

end OSR.Toolkit
