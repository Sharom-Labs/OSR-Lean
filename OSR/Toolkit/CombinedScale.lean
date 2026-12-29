module

public import OSR.Toolkit.LocallyConstantFactor
import OSR.Toolkit.LocallyConstantScale

@[expose] public section

/-! Extract the constant real scale from one factor of an integration rule. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

abbrev combinedScaleSource (c : String) : Expr := .pow (.app2 .mul (.var c) (.var "x")) (.var "m")
abbrev combinedScaleResidual : Expr := .pow (.var "x") (.var "m")
abbrev combinedScaleCoefficient (c : String) : Expr := .pow (.var c) (.var "m")

def combinedScaleCondition (c : String) : Condition := .or (.int (.var "m")) (.gt (.var c) (.int 0))

/-- Integral orders separate a signed scale; any remaining order separates a positive scale. -/
theorem real_combined_scale (E : HeadInterpretation ℝ) (c : String)
    (hcX : c ≠ "x") (hcI : c ≠ "I1") {F H : Expr} (Ws : List Expr)
    (hF : (factorsOfProduct F).Perm (combinedScaleSource c :: Ws))
    (hH : (factorsOfProduct H).Perm (combinedScaleResidual :: Ws)) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" [combinedScaleCondition c] F
      (.app2 .mul (combinedScaleCoefficient c) (.var "I1")) [("I1", H)] := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.reductionHolds_of_locally_constant_factor [combinedScaleSource c] [combinedScaleResidual] Ws Ws
    hF hH ⟨by decide, by simp [combinedScaleCoefficient, containsNoIntegral, Expr.varList, hcI, Ne.symm hcI]⟩ ?_ ?_
  · intro env _ t
    clear hF hH
    induction Ws with
    | nil => trivial
    | cons a as hs => exact ⟨fun h => ⟨h, rfl⟩, hs⟩
  · intro env hc t h
    let ρ := Function.update env "x" t
    have HR (a : Expr) := termIsDefined_pow_iff_and_exprValue_pow_of_not_closed
      (I := I) (P := P) (ρ := ρ) (a := a) (e := .var "m") (by decide)
    have hS : P.powDefined (env c * t) (env "m") :=
      by
        have hd := (termIsDefined_factors _ _).1 h.self_of_nhds (combinedScaleSource c)
          (hF.mem_iff.2 (by simp))
        simpa [ρ, exprValue, Function.update_of_ne hcX] using ((HR (.app2 .mul (.var c) (.var "x"))).1.mp hd).2.2
    have h_split : P.powDefined t (env "m") ∧ P.powDefined (env c) (env "m") ∧
        P.pow (env c) (env "m") * P.pow t (env "m") = P.pow (env c * t) (env "m") := by
      rcases hc.1 with hi | hp
      · obtain ⟨j, hj⟩ := hi.2
        change env "m" = (j : ℝ) at hj
        have hN := L.pow.ne_zero _ _ hS
        rw [hj]
        exact ⟨L.pow.int_defined t j (right_ne_zero_of_mul hN),
          L.pow.int_defined (env c) j (left_ne_zero_of_mul hN), by rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, mul_zpow]⟩
      · have hf : 0 < env c := by
          simpa [exprValue, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hp.2.2
        rcases hS with hs | ⟨hn, j, hj⟩
        · have ht := pos_of_mul_pos_right hs hf.le
          exact ⟨.inl ht, .inl hf, (Real.mul_rpow hf.le ht.le).symm⟩
        · rw [hj]
          exact ⟨L.pow.int_defined t j (right_ne_zero_of_mul hn),
            L.pow.int_defined (env c) j hf.ne', by rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, mul_zpow]⟩
    have hconst (v : ℝ) : exprValue I P (Function.update env "x" v) (combinedScaleCoefficient c) = P.pow (env c) (env "m") := by
      simp [combinedScaleCoefficient, exprValue, Expr.closed, Function.update_of_ne hcX]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b hb
      have e := List.mem_singleton.1 hb
      subst b
      exact (HR _).1.mpr ⟨trivial, trivial, h_split.1⟩
    · apply (HR (.var c)).1.mpr
      exact ⟨trivial, trivial, by simpa [ρ, exprValue, Function.update_of_ne hcX] using h_split.2.1⟩
    · exact (hasDerivAt_const t (P.pow (env c) (env "m"))).congr_of_eventuallyEq
        (.of_forall fun v => hconst v)
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hconst]
      simpa [combinedScaleSource, combinedScaleResidual, exprValue, Expr.closed, Function.update_of_ne hcX]
        using h_split.2.2

end OSR.Toolkit
