module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LocallyConstantScale
import OSR.Toolkit.RewrittenIntegrand

@[expose] public section

/-! At zero order a defined powered factor is one. Keep the original source domain. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

private theorem zero_order_value (L : InterpretationLaws I P) (T : Expr)
    {env : String → K} {t : K}
    (hc : AllConditionsHold I P env [.eq (.var "p") (.int 0)])
    (hT : TermIsDefined I P (Function.update env "x" t) (.pow T (.var "p"))) :
    exprValue I P (Function.update env "x" t) (.pow T (.var "p")) = 1 := by
  let ρ := Function.update env "x" t
  have hp : exprValue I P ρ (.var "p") = 0 := by
    simpa [ρ, exprValue, Function.update_of_ne (by decide : "p" ≠ "x")] using hc.1.2.2
  have hv := termIsDefined_pow_iff_and_exprValue_pow_of_not_closed
    (I := I) (P := P) (ρ := ρ) (a := T) (e := .var "p") (by decide)
  have hd := (hv.1.mp hT).2.2
  exact hv.2.trans (L.pow_eq_of_zpow_eq 0 (L.pow.ne_zero _ _ hd)
    (by simpa using hp) (zpow_zero _)).2

/-- Remove the right factor of `W * T^p` when `p = 0`. The untouched source
still requires `T^p` to be defined; the residual does not evaluate `T`. -/
theorem InterpretationLaws.reduction_holds_of_zero_order (L : InterpretationLaws I P)
    (W T : Expr) :
    ReductionHoldsForAllExponents I P "x" [.eq (.var "p") (.int 0)]
      (.app2 .mul W (.pow T (.var "p"))) (.var "I1") [("I1", W)] := by
  refine L.reduction_holds_of_rewritten_integrand (by decide) fun env hc t hF => ?_
  let ρ := Function.update env "x" t
  change TermIsDefined I P ρ W ∧ TermIsDefined I P ρ (.pow T (.var "p")) at hF
  refine ⟨hF.1, ?_⟩
  change exprValue I P ρ W = exprValue I P ρ W * exprValue I P ρ (.pow T (.var "p"))
  rw [zero_order_value L T hc hF.2, mul_one]

/-- Remove the left factor of `T^p * W` when `p = 0`. -/
theorem InterpretationLaws.reduction_holds_of_zero_order_left (L : InterpretationLaws I P)
    (W T : Expr) :
    ReductionHoldsForAllExponents I P "x" [.eq (.var "p") (.int 0)]
      (.app2 .mul (.pow T (.var "p")) W) (.var "I1") [("I1", W)] := by
  refine L.reduction_holds_of_rewritten_integrand (by decide) fun env hc t hF => ?_
  let ρ := Function.update env "x" t
  change TermIsDefined I P ρ (.pow T (.var "p")) ∧ TermIsDefined I P ρ W at hF
  refine ⟨hF.2, ?_⟩
  change exprValue I P ρ W = exprValue I P ρ (.pow T (.var "p")) * exprValue I P ρ W
  rw [zero_order_value L T hc hF.1, one_mul]

/-- Remove the middle factor of `(U * T^p) * W` when `p = 0`. -/
theorem InterpretationLaws.reduction_holds_of_zero_order_middle (L : InterpretationLaws I P)
    (U W T : Expr) :
    ReductionHoldsForAllExponents I P "x" [.eq (.var "p") (.int 0)]
      (.app2 .mul (.app2 .mul U (.pow T (.var "p"))) W)
      (.var "I1") [("I1", .app2 .mul U W)] := by
  refine L.reduction_holds_of_rewritten_integrand (by decide) fun env hc t hF => ?_
  let ρ := Function.update env "x" t
  change (TermIsDefined I P ρ U ∧ TermIsDefined I P ρ (.pow T (.var "p"))) ∧ TermIsDefined I P ρ W at hF
  refine ⟨⟨hF.1.1, hF.2⟩, ?_⟩
  change exprValue I P ρ U * exprValue I P ρ W =
    exprValue I P ρ U * exprValue I P ρ (.pow T (.var "p")) * exprValue I P ρ W
  rw [zero_order_value L T hc hF.1.2, mul_one]

end OSR.Toolkit
