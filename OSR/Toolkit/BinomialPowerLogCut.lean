module

public import OSR.HeadSemantics
import OSR.Toolkit.EllipticPiComplex

@[expose] public section

/-! # Thin logarithm cuts for scaled binomial powers -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

abbrev binomialPowerLogArgument : Expr := .app2 .mul (.var "c")
  (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))

abbrev binomialPowerLogSample : Expr :=
  .app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.var "e")) (.var "p"))

abbrev binomialPowerLogMoves : Condition :=
  .ne (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.var "p")) (.int 0)

abbrev binomialPowerLogInSlit (w : Expr) : Condition := .defined (.pow w (.app2 .div (.int 1) (.int 2)))

/-- If the argument is stationary with nonzero `p`, test its constant value at one. -/
def binomialPowerLogSampleChart : Condition := .or binomialPowerLogMoves (.or (.eq (.var "p") (.int 0)) (binomialPowerLogInSlit binomialPowerLogSample))

/-- For `p = 0` test `c` directly, even when the base is undefined at one. -/
def binomialPowerLogConstantChart : Condition := .or binomialPowerLogMoves (.or (binomialPowerLogInSlit (.var "c")) (binomialPowerLogInSlit binomialPowerLogSample))

theorem binomial_power_log_cut_thin (E : HeadInterpretation ℂ) (cs : List Condition) (body : Expr)
    (harg : ∀ env v, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) body →
      (PowerExtension.complexWithHeads E).powDefined v (env "n") ∧
      (PowerExtension.complexWithHeads E).powDefined (env "d" + env "e" * v ^ env "n") (env "p") ∧
      env "c" * (env "d" + env "e" * v ^ env "n") ^ env "p" ≠ 0)
    (hSample : binomialPowerLogSampleChart ∈ cs) (hConstant : binomialPowerLogConstantChart ∈ cs) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs body [binomialPowerLogArgument] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF z hz => ?_
  obtain rfl := List.mem_singleton.1 hz
  have hd := hF.mono fun v hv => harg env v hv
  have heval : ∀ v, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) binomialPowerLogArgument =
      env "c" * (env "d" + env "e" * v ^ env "n") ^ env "p" := by
    intro v
    simp [binomialPowerLogArgument, evalWithPowers, PowerExtension.complexWithHeads]
  refine ⟨hd.mono fun v h => ?_, ?_⟩
  · simp only [binomialPowerLogArgument, DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads,
      Function.update_self, Function.update_of_ne (by decide : "c" ≠ "x"),
      Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "e" ≠ "x"),
      Function.update_of_ne (by decide : "n" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
      Expr.closed, Bool.false_and, Bool.false_or, Bool.false_eq_true, true_and, and_true, false_or] at h ⊢
    tauto
  · have slit_of_half (w : Expr) (hw : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env (.defined (.pow w (.app2 .div (.int 1) (.int 2))))) :
        evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env w ∈ Complex.slitPlane := by
      simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads,
        Int.cast_one, Int.cast_ofNat, true_and] at hw
      rcases hw.2.2 with ⟨_, k, hk, _⟩ | hs | ⟨_, k, hk⟩
      · exact (one_half_ne_int (𝕜 := ℂ) k (by simpa [one_div] using ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
      · exact hs
      · exact (one_half_ne_int (𝕜 := ℂ) k (by simpa [one_div] using hk)).elim
    have hm : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env binomialPowerLogMoves ↔ env "e" * env "n" * env "p" ≠ 0 := by
      simp [binomialPowerLogMoves, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    by_cases h : env "e" * env "n" * env "p" ≠ 0
    · exact Or.inl ((((((HasNonzeroDerivativeNear.var t).pow (right_ne_zero_of_mul (left_ne_zero_of_mul h))
        (hd.mono fun _ hv => hv.1)).const_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))).const_add (env "d")).pow
        (right_ne_zero_of_mul h) (hd.mono fun _ hv => hv.2.1)).const_mul
        (left_ne_zero_of_mul hd.self_of_nhds.2.2) |>.congr heval)
    · have hs := (hc _ hSample : _).resolve_left fun hz => h (hm.mp hz)
      have hk := (hc _ hConstant : _).resolve_left fun hz => h (hm.mp hz)
      by_cases hp : env "p" = 0
      · have hc' : env "c" ∈ Complex.slitPlane := by
          rcases hk with hs | hs
          · exact slit_of_half (.var "c") hs
          · simpa [binomialPowerLogSample, evalWithPowers, PowerExtension.complexWithHeads, hp] using
              slit_of_half binomialPowerLogSample hs
        exact Or.inr (.of_forall fun v => by simpa [heval, hp] using hc')
      · have hen : env "e" * env "n" = 0 := (mul_eq_zero.mp (not_ne_iff.mp h)).resolve_right hp
        have hs' := slit_of_half binomialPowerLogSample (hs.resolve_left fun hz => hp (by
          simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hz))
        rcases mul_eq_zero.mp hen with he | hn
        · exact Or.inr (.of_forall fun v => by simpa [heval, binomialPowerLogSample, evalWithPowers, PowerExtension.complexWithHeads, he] using hs')
        · exact Or.inr (.of_forall fun v => by simpa [heval, binomialPowerLogSample, evalWithPowers, PowerExtension.complexWithHeads, hn] using hs')

end OSR.Toolkit
