module

public import OSR.Toolkit.ConstantFactor

/-!
# Comparing the values in a rule that takes a factor out of an integral

If `∫ F dx = C(x) ∫ H dx` holds around a point for every antiderivative of `H`, then it holds for the one that is 0 at the point, and the
derivative there gives `F = C H`. A rule in which `F` and `C H` have different values at one point is therefore wrong.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- In a rule `∫ F dx = C(x) ∫ H dx`, the value of `F` is the value of `C` times the value of `H`. -/
theorem InterpretationLaws.value_eq_factor_mul_residual_of_reductionHoldsAt (L : InterpretationLaws I P) {env : String → 𝕜} {F C H : Expr}
    {n : String} (hn : n ≠ "x" ∧ containsNoIntegral [n] C = true) {t : 𝕜}
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) F)
    (hC : DifferentiableAt 𝕜 (fun v => exprValue I P (Function.update env "x" v) C) t)
    (h : ReductionHoldsAt I P env F (.app2 .mul C (.var n)) [(n, H)]) :
    evalWithPowers I P (Function.update env "x" t) F =
      exprValue I P (Function.update env "x" t) C * evalWithPowers I P (Function.update env "x" t) H := by
  let b := evalWithPowers I P (Function.update env "x" t) H
  have hΦ : HasDerivAt (fun v : 𝕜 => b * (v - t)) b t := by
    simpa using ((hasDerivAt_id t).sub_const t).const_mul b
  have d := ((h t hF).2 (fun _ v => b * (v - t)) fun i hi => by obtain rfl := List.mem_singleton.1 hi; exact hΦ).2
  have e : (fun v => evalWithPowers I P (assignmentWithIntegralValues env [n] (fun _ v => b * (v - t)) "x" v) (.app2 .mul C (.var n))) =
      fun v => exprValue I P (Function.update env "x" v) C * (b * (v - t)) :=
    funext fun v => (L.evalWithPowers_mul_integral_variable hn env _ v).1
  simp only [List.map_cons, List.map_nil] at d
  rw [e] at d
  simpa using d.unique (hC.hasDerivAt.mul hΦ)

end OSR.Toolkit
