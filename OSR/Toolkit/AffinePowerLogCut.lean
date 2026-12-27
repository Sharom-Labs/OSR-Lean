module

public import OSR.Toolkit.BranchCuts
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.EllipticPiComplex

@[expose] public section

/-! # The logarithm cut of a scaled power of an affine expression -/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

abbrev affinePowerLogArgumentNamed (c d e n : String) : Expr :=
  .app2 .mul (.var c) (.pow (.app2 .add (.var d) (.app2 .mul (.var e) (.var "x"))) (.var n))

/-- When the logarithm has order zero, its argument is the constant `c`. -/
def affinePowerLogZeroOrderChartNamed (c n : String) : Condition :=
  .or (.ne (.var n) (.int 0)) (.defined (.pow (.var c) (.app2 .div (.int 1) (.int 2))))

/-- When the affine slope vanishes, the argument is `c d^n`. -/
def affinePowerLogZeroSlopeChartNamed (c d e n : String) : Condition :=
  .or (.ne (.var e) (.int 0)) (.defined (.pow (.app2 .mul (.var c) (.pow (.var d) (.var n)))
    (.app2 .div (.int 1) (.int 2))))

abbrev affinePowerLogArgument := affinePowerLogArgumentNamed "c" "d" "e" "n"
abbrev affinePowerLogZeroOrderChart := affinePowerLogZeroOrderChartNamed "c" "n"
abbrev affinePowerLogZeroSlopeChart := affinePowerLogZeroSlopeChartNamed "c" "d" "e" "n"

theorem affine_power_log_cut_thin_named (E : HeadInterpretation ℂ) {F : Expr} {cs : List Condition}
    {c d e n : String} (hcx : c ≠ "x") (hdx : d ≠ "x") (hex : e ≠ "x") (hnx : n ≠ "x")
    (hsub : containsSubterm (.app1 .ln (affinePowerLogArgumentNamed c d e n)) F = true)
    (horder : (affinePowerLogZeroOrderChartNamed c n) ∈ cs) (hslope : (affinePowerLogZeroSlopeChartNamed c d e n) ∈ cs) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs F [(affinePowerLogArgumentNamed c d e n)] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF z hz => ?_
  obtain rfl := List.mem_singleton.1 hz
  have hlog := hF.mono fun v hv => (definedWithPowers_of_containsSubterm F hsub).1 hv
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (env d + env e * v) (env n) :=
    hlog.mono fun v hv => by simpa only [evalWithPowers, Function.update_self, Function.update_of_ne hdx, Function.update_of_ne hex, Function.update_of_ne hnx] using
      hv.1.2.2.2.resolve_left (by simp [Expr.closed])
  have hc0 : env c ≠ 0 := by
    have H := left_ne_zero_of_mul hlog.self_of_nhds.2
    simpa only [evalWithPowers, Function.update_of_ne hcx] using H
  have hev (v : ℂ) : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) (affinePowerLogArgumentNamed c d e n) =
      env c * (env d + env e * v) ^ env n := by
    simp [affinePowerLogArgumentNamed, evalWithPowers, PowerExtension.complexWithHeads, hcx, hdx, hex, hnx]
  refine ⟨hlog.mono fun v hv => hv.1, ?_⟩
  by_cases hn : env n = 0
  · have htest := hc (affinePowerLogZeroOrderChartNamed c n) horder
    have hw : (PowerExtension.complexWithHeads E).powDefined (env c) (1 / 2) := by
      obtain h | h := htest
      · exact ((show env n ≠ 0 by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h) hn).elim
      · simp [ConditionHoldsWithPowers, DefinedWithPowers, Expr.closed, evalWithPowers,
          PowerExtension.complexWithHeads, ← one_div] at h ⊢
        rcases h with ⟨k, hk, _⟩ | h | h
        · exact (one_half_ne_int (𝕜 := ℂ) k (((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
        · exact Or.inl h
        · exact Or.inr h
    exact .inr (.of_forall fun v => by simpa [hev, hn] using (complex_power_half_defined_iff_mem_slitPlane _).1 hw)
  by_cases he : env e = 0
  · have htest := hc (affinePowerLogZeroSlopeChartNamed c d e n) hslope
    have hw : (PowerExtension.complexWithHeads E).powDefined (env c * env d ^ env n) (1 / 2) := by
      obtain h | h := htest
      · exact ((show env e ≠ 0 by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h) he).elim
      · simp [ConditionHoldsWithPowers, DefinedWithPowers, Expr.closed, evalWithPowers,
          PowerExtension.complexWithHeads, ← one_div] at h ⊢
        rcases h.2 with ⟨k, hk, _⟩ | h' | h'
        · exact (one_half_ne_int (𝕜 := ℂ) k (((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
        · exact Or.inl h'
        · exact Or.inr h'
    exact .inr (.of_forall fun v => by simpa [hev, he] using (complex_power_half_defined_iff_mem_slitPlane _).1 hw)
  exact .inl (((((HasNonzeroDerivativeNear.var t).const_mul he).const_add (env d)).pow hn hd).const_mul hc0 |>.congr hev)

theorem affine_power_log_cut_thin (E : HeadInterpretation ℂ) {F : Expr} {cs : List Condition}
    (hsub : containsSubterm (.app1 .ln affinePowerLogArgument) F = true)
    (horder : affinePowerLogZeroOrderChart ∈ cs) (hslope : affinePowerLogZeroSlopeChart ∈ cs) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs F [affinePowerLogArgument] :=
  affine_power_log_cut_thin_named E (by decide) (by decide) (by decide) (by decide) hsub horder hslope

abbrev secondaryMonomialLogArgument : Expr := .app2 .mul (.var "f") (.pow (.var "x") (.var "m"))

def secondaryMonomialLogChart : Condition := .or (.ne (.var "m") (.int 0))
  (.defined (.pow (.var "f") (.app2 .div (.int 1) (.int 2))))

/-- Add the cut of `Log(f x^m)` to an existing list of thin cuts. -/
theorem branchCutsAreThin_cons_secondary_monomial_log {E : HeadInterpretation ℂ} {F : Expr} {cs : List Condition} {es : List Expr}
    (h : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F es)
    (hsub : containsSubterm (.app1 .ln secondaryMonomialLogArgument) F = true)
    (hchart : secondaryMonomialLogChart ∈ cs) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs F (secondaryMonomialLogArgument :: es) := by
  refine branchCutsAreThin_cons h ?_
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF z hz => ?_
  obtain rfl := List.mem_singleton.1 hz
  have hlog := hF.mono fun v hv => (definedWithPowers_of_containsSubterm F hsub).1 ((definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 hv).1
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "m") :=
    hlog.mono fun _ hv => hv.1.2.2.2.resolve_left (by simp [Expr.closed])
  have hf0 : env "f" ≠ 0 := left_ne_zero_of_mul hlog.self_of_nhds.2
  have hev (v : ℂ) : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) secondaryMonomialLogArgument =
      env "f" * v ^ env "m" := by
    simp [secondaryMonomialLogArgument, evalWithPowers, PowerExtension.complexWithHeads]
  refine ⟨hlog.mono fun _ hv => hv.1, ?_⟩
  by_cases hm : env "m" = 0
  · have htest := hc secondaryMonomialLogChart hchart
    have hw : (PowerExtension.complexWithHeads E).powDefined (env "f") (1 / 2) := by
      obtain h | h := htest
      · exact ((show env "m" ≠ 0 by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h) hm).elim
      · simp [ConditionHoldsWithPowers, DefinedWithPowers, Expr.closed, evalWithPowers,
          PowerExtension.complexWithHeads, ← one_div] at h ⊢
        rcases h with ⟨k, hk, _⟩ | h | h
        · exact (one_half_ne_int (𝕜 := ℂ) k (((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
        · exact Or.inl h
        · exact Or.inr h
    exact .inr (.of_forall fun v => by simpa [hev, hm] using (complex_power_half_defined_iff_mem_slitPlane _).1 hw)
  exact .inl ((((HasNonzeroDerivativeNear.var t).pow hm hd).const_mul hf0).congr hev)

end OSR.Toolkit
