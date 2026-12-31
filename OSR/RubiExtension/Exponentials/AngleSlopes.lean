module

public import OSR.Toolkit.LogarithmicDerivative

@[expose] public section

namespace OSR.RubiExtension.Exponentials

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

/-- The four noncanonical circular heads in the normalization rules, in the
order tangent, cotangent, secant, cosecant. Poles are not canceled. -/
theorem circular_angle_slopes (L : TrigAndExpLaws I) {u : 𝕜 → 𝕜} {t ls lc : 𝕜}
    (hS : HasLogarithmicDerivativeAsLeftFactorAt (fun x => I.sin (u x)) ls t)
    (hC : HasLogarithmicDerivativeAsLeftFactorAt (fun x => I.cos (u x)) lc t) :
    HasLogarithmicDerivativeAsLeftFactorAt (fun x => I.tan (u x)) (ls - lc) t ∧
    HasLogarithmicDerivativeAsLeftFactorAt (fun x => I.fn .cot (u x)) (lc - ls) t ∧
    HasLogarithmicDerivativeAsLeftFactorAt (fun x => I.fn .sec (u x)) (-lc) t ∧
    HasLogarithmicDerivativeAsLeftFactorAt (fun x => I.fn .csc (u x)) (-ls) t := by
  refine ⟨?_, ?_, hC.inv.congr (.of_forall fun x => L.sec_eq (u x)),
    hS.inv.congr (.of_forall fun x => L.csc_eq (u x))⟩
  · simpa only [sub_eq_add_neg] using (hS.mul hC.inv).congr (.of_forall fun x => L.tan_eq (u x))
  · simpa only [sub_eq_add_neg] using (hC.mul hS.inv).congr (.of_forall fun x => L.cot_eq (u x))

/-- The identical logarithmic orders for the reciprocal and quotient
hyperbolic heads; these identities work over both fields. -/
theorem hyperbolic_angle_slopes (L : TrigAndExpLaws I) {u : 𝕜 → 𝕜} {t ls lc : 𝕜}
    (hS : HasLogarithmicDerivativeAsLeftFactorAt (fun x => I.fn .sinh (u x)) ls t)
    (hC : HasLogarithmicDerivativeAsLeftFactorAt (fun x => I.fn .cosh (u x)) lc t) :
    HasLogarithmicDerivativeAsLeftFactorAt (fun x => I.fn .tanh (u x)) (ls - lc) t ∧
    HasLogarithmicDerivativeAsLeftFactorAt (fun x => I.fn .coth (u x)) (lc - ls) t ∧
    HasLogarithmicDerivativeAsLeftFactorAt (fun x => I.fn .sech (u x)) (-lc) t ∧
    HasLogarithmicDerivativeAsLeftFactorAt (fun x => I.fn .csch (u x)) (-ls) t := by
  refine ⟨?_, ?_, hC.inv.congr (.of_forall fun x => L.sech_eq (u x)),
    hS.inv.congr (.of_forall fun x => L.csch_eq (u x))⟩
  · simpa only [sub_eq_add_neg] using (hS.mul hC.inv).congr (.of_forall fun x => L.tanh_eq (u x))
  · simpa only [sub_eq_add_neg] using (hC.mul hS.inv).congr (.of_forall fun x => L.coth_eq (u x))

end OSR.RubiExtension.Exponentials
