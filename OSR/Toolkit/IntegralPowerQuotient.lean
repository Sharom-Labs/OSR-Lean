module

public import OSR.Toolkit.LocallyConstantScale
import OSR.Toolkit.IntegralScaledFactor

@[expose] public section

/-! # Integral orders in a quotient of scaled powers -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Transfer an integral power with coefficient `u^m / v^m`. -/
theorem InterpretationLaws.rewriting_holds_of_integral_power_quotient
    (L : InterpretationLaws I P) {cs : List Condition} {F C H : Expr} {n : String}
    (u u' v v' c m : Expr) (ts : List (String × Expr))
    (hs : splitCheck cs F H u v' c m ts = true)
    (hi : hasCondition cs (.int m) = true)
    (hC : checkFactorsOfConstant C n [.pow u' m, .pow (.pow v m) (.int (-1))] = true)
    (hr : PowerOfProductSplits I P cs u u' v v' c) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] := by
  obtain ⟨hn, hc⟩ := checkFactorsOfConstant.exprValue_eq_prod_and_defined_iff (I := I) (P := P) hC
  refine L.reduction_holds_of_integral_scaled_factor u u' v v' c m ts hs hi hn hr ?_
  simp only [splitCheck, Bool.and_eq_true, Bool.not_eq_true'] at hs
  intro env hcs j hj hcD hc0 t
  dsimp only
  intro hu hv hv0 huv
  have hm := (L.exprValue_update_of_not_occurs t hs.1.1.1.2).1.trans hj
  have hmd := (L.exprValue_update_of_not_occurs t hs.1.1.1.2).2.2 (hcs.conditionHolds_of_contains_condition hi).1
  have hu0 : exprValue I P (Function.update env "x" t) u' ≠ 0 := huv.symm ▸ mul_ne_zero hc0 hv0
  have d1 := hm.symm ▸ L.pow.int_defined (exprValue I P (Function.update env "x" t) u') j hu0
  have d2 := hm.symm ▸ L.pow.int_defined (exprValue I P (Function.update env "x" t) v) j hv0
  have uD := termIsDefined_pow_iff_and_exprValue_pow_of_not_closed (a := u') (ρ := Function.update env "x" t) (I := I) (P := P) hs.1.1.1.1.2
  have vD := termIsDefined_pow_iff_and_exprValue_pow_of_not_closed (a := v) (ρ := Function.update env "x" t) (I := I) (P := P) hs.1.1.1.1.2
  refine ⟨(hc _).2.2 ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨uD.1.2 ⟨hu, hmd, d1⟩, termIsDefined_inv.1.2 ⟨vD.1.2 ⟨hv, hmd, d2⟩, by
      rw [vD.2, hm, L.pow.pow_int]; exact zpow_ne_zero _ hv0⟩⟩
  · simp only [(hc _).1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, uD.2,
      vD.2, termIsDefined_inv.2, hm, L.pow.pow_int, huv, mul_zpow, mul_inv_cancel_right₀ (zpow_ne_zero _ hv0)]

end OSR.Toolkit
