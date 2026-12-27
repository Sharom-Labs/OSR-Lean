module

public import OSR.HeadSemantics
import OSR.Toolkit.EllipticPiComplex

@[expose] public section

/-! # The cut of the logarithm of a scaled monomial -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

abbrev monomialLogArgument : Expr := .app2 .mul (.var "c") (.pow (.var "x") (.var "n"))

/-- A constant argument must already lie in the slit plane for the cut to be thin. -/
def monomialLogChart : Condition := .or (.ne (.var "n") (.int 0))
  (.defined (.pow (.var "c") (.app2 .div (.int 1) (.int 2))))

theorem monomial_log_cut_thin (E : HeadInterpretation ℂ) (cs : List Condition)
    (body : Expr)
    (hpow : ∀ (env : String → ℂ) (v : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) body →
        (PowerExtension.complexWithHeads E).powDefined v (env "n") ∧ (env "c" * v ^ env "n") ≠ 0)
    (hcs : ∀ env : String → ℂ,
      (∀ d ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env d) → env "n" ≠ 0 ∨ env "c" ∈ Complex.slitPlane) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs body [monomialLogArgument] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF d hd => ?_
  obtain rfl := List.mem_singleton.1 hd
  have hn := hF.mono fun v h => (hpow env v h).1
  have harg := hF.mono fun v h => (hpow env v h).2
  refine ⟨hn.mono fun _ h => ⟨trivial, trivial, trivial, Or.inr h⟩, ?_⟩
  have heval : ∀ v, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) monomialLogArgument = env "c" * v ^ env "n" := by
    intro v
    simp [monomialLogArgument, evalWithPowers, PowerExtension.complexWithHeads]
  by_cases hN : env "n" = 0
  · have hC := (hcs env hc).resolve_left (not_not_intro hN)
    exact Or.inr (Eventually.of_forall fun v => by simpa [heval, hN] using hC)
  · have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul harg.self_of_nhds
    exact Or.inl ((((HasNonzeroDerivativeNear.var t).pow hN hn).const_mul hc0).congr heval)

theorem monomial_log_chart_slit (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hc : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env monomialLogChart) :
    env "n" ≠ 0 ∨ env "c" ∈ Complex.slitPlane := by
  simp [monomialLogChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complexWithHeads, Expr.closed] at hc
  refine hc.imp_right fun h => ?_
  rcases h with ⟨k, hk, _⟩ | hs | ⟨_, k, hk⟩
  · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
  · exact hs
  · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact hk)).elim

end OSR.Toolkit
