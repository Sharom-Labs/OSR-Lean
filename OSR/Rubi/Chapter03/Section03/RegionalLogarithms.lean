module

public import OSR.Toolkit.ExchangedLogarithms

@[expose] public section

/-! # Exchange a logarithm argument on the domain of a partial weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Value `w*T`, with the domain of `w*(a+b*ln T)^p`. The zero multiple is strict: it still
requires the powered logarithm to be defined, including at zeros of `w`. -/
def regionalLogProbe (w a b p T : Expr) : Expr :=
  .app2 .add (.app2 .mul w T) (.app2 .mul (.int 0) (.pow (.app2 .add a (.app2 .mul b (.app1 .ln T))) p))

/-- Compare the weighted log arguments; also require the replacement powered logarithm to have
values on the source domain. -/
def regionalLogCondition (w a b p T S : Expr) : Condition :=
  .pred Heads.rewritesSymbol "x" (.args [regionalLogProbe w a b p T, regionalLogProbe w a b p S]) .nil

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem regional_log_probe_defined {env : String → 𝕜} {w a b p T : Expr} :
    DefinedWithPowers I P env (regionalLogProbe w a b p T) ↔
    DefinedWithPowers I P env (.logarithmPower w a b p T) := by
  constructor
  · intro h
    exact ⟨h.1.1, h.2.2⟩
  · intro h
    exact ⟨⟨h.1, definedWithPowers_of_logarithmPower h⟩, trivial, h.2⟩

private theorem regional_log_probe_value {env : String → 𝕜} {w a b p T : Expr} :
    evalWithPowers I P env (regionalLogProbe w a b p T) = evalWithPowers I P env w * evalWithPowers I P env T := by
  simp [regionalLogProbe, evalWithPowers]

private theorem regional_log_same_value {env : String → 𝕜} {w a b p T S : Expr}
    (hS : DefinedWithPowers I P env (regionalLogProbe w a b p S))
    (he : evalWithPowers I P env (regionalLogProbe w a b p T) = evalWithPowers I P env (regionalLogProbe w a b p S)) :
    DefinedWithPowers I P env (.logarithmPower w a b p S) ∧
    evalWithPowers I P env (.logarithmPower w a b p S) = evalWithPowers I P env (.logarithmPower w a b p T) := by
  refine ⟨regional_log_probe_defined.1 hS, ?_⟩
  rw [regional_log_probe_value, regional_log_probe_value] at he
  by_cases hw : evalWithPowers I P env w = 0
  · simp [Expr.logarithmPower, evalWithPowers, hw]
  · have h := (mul_left_cancel₀ hw he).symm
    simp only [Expr.logarithmPower, evalWithPowers, h]

theorem regional_log_reduction (hR : ReadsRewrites I) (w a b p T S : Expr) :
    ReductionHoldsForAllExponents I P "x" [regionalLogCondition w a b p T S]
      (.logarithmPower w a b p T) (.var "I1") [("I1", .logarithmPower w a b p S)] := by
  refine reductionHoldsForAllExponents_of_eventually_same_value (by decide) fun env hc t hF => ?_
  have h := hc _ List.mem_cons_self
  have hF' := hF.mono fun _ hv => regional_log_probe_defined.2 hv
  have hS := hR _ _ h.2.2 t hF'
  exact (hF'.and hS).mono fun _ hv => regional_log_same_value hv.2.1 hv.2.2

end

/-- A regional equality of the arguments implies the declared predicate for any weight supported
on that region. `rewrites` requires both sides to have a value somewhere; here it suffices that
the source with its weight has one. No nonzero-value assumption on the weight is made. -/
theorem regional_log_condition_of_chart {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex [Heads.rewrites]) {env : String → ℂ} {w a b p T S : Expr} {U : Set ℂ}
    (hw : ∀ v, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) w → v ∈ U)
    (hne : ∃ v, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) (.logarithmPower w a b p T))
    (hS : ∀ v ∈ U, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) T →
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) S ∧
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) S =
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) T) :
    ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env (regionalLogCondition w a b p T S) := by
  have hpoint := fun v hv => logarithmPower_same_value
    (hS v (hw v ((show DefinedWithPowers _ _ _ (.logarithmPower w a b p T) from hv).1))) hv
  obtain ⟨v, hv⟩ := hne
  have hv' := hpoint v hv
  refine ⟨trivial, ⟨⟨v, regional_log_probe_defined.2 hv⟩, ⟨v, regional_log_probe_defined.2 hv'.1⟩, trivial⟩, ?_⟩
  apply (hE _ List.mem_cons_self _ rfl _ _).2
  intro t ht
  filter_upwards [ht] with y hy
  have hd := regional_log_probe_defined.1 hy
  refine ⟨regional_log_probe_defined.2 (hpoint y hd).1, ?_⟩
  rw [regional_log_probe_value, regional_log_probe_value,
    (hS y (hw y hd.1) (definedWithPowers_of_logarithmPower hd)).2]


/-! ## Exact half-power witnesses used by the two regional rules -/

/-- An arbitrary function that is 1 on a chart and undefined elsewhere. -/
noncomputable def regionalLogSampleHeads (w : String) (U : Set ℂ) : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(Heads.rewritesSymbol, Heads.rewritesMeaning)] with
    fn := fun _ _ => 1,
    fnDefined := fun name xs => name = w ∧ ∃ y ∈ U, xs = [y] }

theorem regionalLogSampleHeads_admits (w : String) (U : Set ℂ) :
    (regionalLogSampleHeads w U).Admits HeadSemantics.complex [Heads.rewrites] := by
  intro h hh m hm
  obtain rfl := List.mem_singleton.1 hh
  obtain rfl : Heads.rewritesMeaning = m := Option.some.inj hm
  simp [regionalLogSampleHeads, HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, Heads.rewrites,
    Heads.rewritesMeaning, lookupMeaning]

/-- The principal half-power of i, written so the sign of its products can be checked. -/
noncomputable def regionalHalfI : ℂ := (1 + Complex.I) * (↑(Real.sqrt 2) : ℂ)⁻¹

theorem regional_half_i_sq : regionalHalfI ^ (2 : ℕ) = Complex.I := by
  have hr : (↑(Real.sqrt 2) : ℂ) ^ (2 : ℕ) = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [regionalHalfI, mul_pow, inv_pow, hr, add_sq, Complex.I_sq]
  ring

theorem regional_half_i : Complex.I ^ (2⁻¹ : ℂ) = regionalHalfI := by
  rw [← regional_half_i_sq]
  apply Complex.sq_cpow_two_inv
  simp [regionalHalfI, ← Complex.ofReal_inv, Complex.mul_re]

theorem regional_half_i_inv : regionalHalfI⁻¹ = (1 - Complex.I) * (↑(Real.sqrt 2) : ℂ)⁻¹ := by
  have hr : (↑(Real.sqrt 2) : ℂ) ^ (2 : ℕ) = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hz : (↑(Real.sqrt 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  apply inv_eq_of_mul_eq_one_left
  rw [regionalHalfI]
  field_simp
  linear_combination -(Complex.I_sq) - hr

/-- The square root of a nonzero square is the root with positive real part, when one exists. -/
theorem regional_half_of_sq_of_neg_re {z : ℂ} (h : z.re < 0) :
    (z ^ (2 : ℕ)) ^ (2⁻¹ : ℂ) = -z := by
  rw [← neg_sq]
  apply Complex.sq_cpow_two_inv
  simpa using neg_pos.mpr h

end OSR.Rubi
