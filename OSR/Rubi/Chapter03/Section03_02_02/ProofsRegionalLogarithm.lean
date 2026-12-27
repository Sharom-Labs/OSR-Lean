module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03.RegionalLogarithms
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRule016WithExchangedLogarithm
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Exchange the logarithm of a quotient power on a complex region -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def regional016Weight : Expr := .fn "w" (.args [(.var "x")])

def regional016Source : Expr := .app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.var "mn"))

def regional016Target : Expr := .app2 .mul (.var "K") (.pow (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))) (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int (-1)))) (.var "n"))

/-- The correction factor is fixed only on the domain of the partial weight. -/
def rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion : CalculusRule := { rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingCorrected with
  id := "integration.rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion"
  conditions := [regionalLogCondition regional016Weight (.var "A") (.var "B") (.var "p") regional016Source regional016Target]
  description := "Normalize the logarithm argument on the region of definition of w" }

def rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion.heads : List HeadSemantics := [Heads.rewrites]

theorem rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion_holds_complex :
    rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion.HoldsForAllExponentsWithHeads rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.rewrites, rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion.heads], fun E hE => ?_⟩
  exact regional_log_reduction (reads_rewrites_complex List.mem_cons_self hE) regional016Weight (.var "A") (.var "B") (.var "p") regional016Source regional016Target

/-- The two affine bases of the quotient, read as functions on ℂ. -/
def regional016U (env : String → ℂ) (z : ℂ) : ℂ := env "u0" + env "u1" * z
def regional016V (env : String → ℂ) (z : ℂ) : ℂ := env "v0" + env "v1" * z

/-- Choose the normalization at the center of the chart. -/
def regional016Factor (env : String → ℂ) (t : ℂ) : ℂ :=
  env "e" * (regional016U env t ^ env "n" *
    (regional016V env t ^ env "n" * (regional016U env t * (regional016V env t)⁻¹) ^ env "n")⁻¹)

private theorem regional016_chart (env : String → ℂ) (t : ℂ)
    (hu : regional016U env t ∈ Complex.slitPlane) (hv : regional016V env t ∈ Complex.slitPlane)
    (hq : regional016U env t * (regional016V env t)⁻¹ ∈ Complex.slitPlane) :
    ∃ U : Set ℂ, IsOpen U ∧ t ∈ U ∧ ∀ z ∈ U,
      regional016U env z ∈ Complex.slitPlane ∧ regional016V env z ∈ Complex.slitPlane ∧
      regional016U env z * (regional016V env z)⁻¹ ∈ Complex.slitPlane ∧
      regional016Factor env t * (regional016U env z * (regional016V env z)⁻¹) ^ env "n" =
        env "e" * regional016U env z ^ env "n" * regional016V env z ^ (-(env "n")) := by
  have cu : ContinuousAt (regional016U env) t := continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have cv : ContinuousAt (regional016V env) t := continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have cq : ContinuousAt (fun z => regional016U env z * (regional016V env z)⁻¹) t :=
    cu.mul (cv.inv₀ (Complex.slitPlane_ne_zero hv))
  have h := quotient_factor_eventually_const (env "n") cu cv hu hv hq
  have H : ∀ᶠ z in 𝓝 t,
      regional016U env z ∈ Complex.slitPlane ∧ regional016V env z ∈ Complex.slitPlane ∧
      regional016U env z * (regional016V env z)⁻¹ ∈ Complex.slitPlane ∧
      regional016Factor env t * (regional016U env z * (regional016V env z)⁻¹) ^ env "n" =
        env "e" * regional016U env z ^ env "n" * regional016V env z ^ (-(env "n")) := by
    filter_upwards [cu.eventually (Complex.isOpen_slitPlane.mem_nhds hu),
      cv.eventually (Complex.isOpen_slitPlane.mem_nhds hv), cq.eventually (Complex.isOpen_slitPlane.mem_nhds hq), h]
      with z huz hvz hqz hz
    refine ⟨huz, hvz, hqz, ?_⟩
    have hV : regional016V env z ^ env "n" ≠ 0 := by
      simp [Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hvz]
    have hQ : (regional016U env z * (regional016V env z)⁻¹) ^ env "n" ≠ 0 := by
      simp [Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hqz]
    rw [regional016Factor, ← hz, Complex.cpow_neg, mul_inv_rev]
    field_simp
    exact mul_div_cancel_right₀ _ (by simpa [div_eq_mul_inv] using hQ)
  obtain ⟨U, hSub, hOpen, ht⟩ := mem_nhds_iff.1 H
  exact ⟨U, hOpen, ht, hSub⟩

/-- On an open chart around the center, the same K works for any partial weight supported
there for which the source has a value. In particular the weight may vanish at the center. -/
theorem rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion_coverage (env : String → ℂ) (t : ℂ)
    (hn : env "n" + env "mn" = 0)
    (hu : regional016U env t ∈ Complex.slitPlane) (hv : regional016V env t ∈ Complex.slitPlane)
    (hq : regional016U env t * (regional016V env t)⁻¹ ∈ Complex.slitPlane) :
    ∃ U : Set ℂ, IsOpen U ∧ t ∈ U ∧
    ∀ (E : HeadInterpretation ℂ), E.Admits HeadSemantics.complex rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion.heads →
      (∀ z, E.fnDefined "w" [z] → z ∈ U) →
      (∃ z, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update (Function.update env "K" (regional016Factor env t)) "x" z)
        rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion.body) →
      ∀ condition ∈ rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
          (PowerExtension.complexWithHeads E) (Function.update env "K" (regional016Factor env t)) condition := by
  obtain ⟨U, hOpen, ht, hU⟩ := regional016_chart env t hu hv hq
  refine ⟨U, hOpen, ht, fun E hE hw hne condition hc => ?_⟩
  obtain rfl : condition = regionalLogCondition regional016Weight (.var "A") (.var "B") (.var "p") regional016Source regional016Target := List.mem_singleton.1 hc
  refine regional_log_condition_of_chart hE (U := U) (fun z hz => hw z ?_) hne (fun z hz _ => ?_)
  · simpa [regional016Weight, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation] using hz
  obtain ⟨hu', hv', hq', he'⟩ := hU z hz
  have hn' : env "mn" = -(env "n") := eq_neg_of_add_eq_zero_right hn
  have hv0 := Complex.slitPlane_ne_zero hv'
  refine ⟨?_, ?_⟩
  · simp [regional016Target, regional016U, regional016V, DefinedWithPowers, evalWithPowers,
      PowerExtension.complexWithHeads, Expr.closed, Function.update, Complex.cpow_neg, Complex.cpow_one]
    exact ⟨Or.inl hv0, Or.inl hq'⟩
  · simpa [regional016Source, regional016Target, evalWithPowers, PowerExtension.complexWithHeads,
      Complex.cpow_neg, Complex.cpow_one, Function.update, regional016U, regional016V, hn'] using he'

/-! ## A witness in each of two charts -/

def quotientSample (k : String) : ℂ :=
  if k ∈ ["u1", "e", "A", "p"] then 1 else if k = "v0" then Complex.I
  else if k = "n" then 2⁻¹ else if k = "mn" then -(2⁻¹) else 0

abbrev quotientPositive : ℂ := Complex.I
abbrev quotientNegative : ℂ := (1 - 2 * Complex.I) ^ (2 : ℕ)

private theorem quotient_sample_positive : regional016Factor quotientSample quotientPositive = 1 := by
  simp [regional016Factor, regional016U, regional016V, quotientSample]

private theorem quotient_sample_negative : regional016Factor quotientSample quotientNegative = -1 := by
  let s : ℂ := 1 - 2 * Complex.I
  have hr : (regionalHalfI⁻¹).re = (Real.sqrt 2)⁻¹ := by
    rw [regional_half_i_inv, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re, Complex.I_re, sub_zero, one_mul, mul_zero]
  have hi : (regionalHalfI⁻¹).im = -(Real.sqrt 2)⁻¹ := by
    rw [regional_half_i_inv, ← Complex.ofReal_inv]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.I_re, Complex.one_im, Complex.I_im, sub_zero, zero_sub, one_mul, mul_zero, zero_add, neg_one_mul]
  have hneg : (s * regionalHalfI⁻¹).re < 0 := by
    rw [Complex.mul_re, hr, hi]
    simp [s, Complex.mul_re, Complex.mul_im]
  have hs : (s ^ (2 : ℕ)) ^ (2⁻¹ : ℂ) = s := by
    apply Complex.sq_cpow_two_inv
    norm_num [s, Complex.mul_re]
  have hq : (s ^ (2 : ℕ) * Complex.I⁻¹) ^ (2⁻¹ : ℂ) = -(s * regionalHalfI⁻¹) := by
    rw [← regional_half_i_sq, ← inv_pow, ← mul_pow, regional_half_of_sq_of_neg_re hneg]
  change regional016Factor quotientSample (s ^ (2 : ℕ)) = -1
  simp [regional016Factor, regional016U, regional016V, quotientSample]
  rw [Complex.inv_I, mul_neg] at hq
  rw [hs, hq, regional_half_i, inv_neg, neg_mul, mul_neg]
  have hs0 : s ≠ 0 := by
    intro hh
    have := congrArg Complex.re hh
    norm_num [s, Complex.mul_re] at this
  have hr0 : regionalHalfI ≠ 0 := by
    rw [← regional_half_i]
    simp [Complex.cpow_eq_zero_iff, Complex.I_ne_zero]
  field_simp

def QuotientSampleInstance (t K : ℂ) : Prop :=
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion.heads ∧
      (∀ c ∈ rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion.conditions, ConditionHoldsWithPowers
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update quotientSample "K" K) c) ∧
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update (Function.update quotientSample "K" K) "x" t)
        rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion.body

private theorem quotient_sample_instance (t : ℂ) {K : ℂ}
    (hu : t ∈ Complex.slitPlane) (hq : t * Complex.I⁻¹ ∈ Complex.slitPlane)
    (hK : regional016Factor quotientSample t = K) : QuotientSampleInstance t K := by
  have hI : Complex.I ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  obtain ⟨U, _, ht, hU⟩ := rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion_coverage
    quotientSample t (by simp [quotientSample])
    (by simpa [regional016U, quotientSample] using hu)
    (by simpa [regional016V, quotientSample] using hI)
    (by simpa [regional016U, regional016V, quotientSample] using hq)
  rw [hK] at hU
  let E := regionalLogSampleHeads "w" U
  have hE : E.Admits HeadSemantics.complex rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion.heads := regionalLogSampleHeads_admits _ _
  have hD : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update (Function.update quotientSample "K" K) "x" t)
      rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion.body := by
    change DefinedWithPowers _ _ _ (.logarithmPower regional016Weight (.var "A") (.var "B") (.var "p") regional016Source)
    dsimp [E]
    simp [regional016Weight, regional016Source, Expr.logarithmPower, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      Function.update, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, regionalLogSampleHeads, quotientSample, ht, hu, hI,
      Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hu, Complex.I_ne_zero]
  exact ⟨E, hE, hU E hE (fun z h => by obtain ⟨_, y, hy, he⟩ := h; rwa [List.singleton_inj.mp he]) ⟨t, hD⟩, hD⟩

/-- The same parameters need `K = 1` in one chart and `K = -1` in the other. -/
theorem rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewritingOnRegion_instance :
    QuotientSampleInstance quotientPositive 1 ∧ QuotientSampleInstance quotientNegative (-1) := by
  constructor
  · exact quotient_sample_instance _ (by simp [Complex.mem_slitPlane_iff])
      (by simp [mul_inv_cancel₀ Complex.I_ne_zero, Complex.mem_slitPlane_iff]) quotient_sample_positive
  · exact quotient_sample_instance _ (by norm_num [Complex.mem_slitPlane_iff, pow_two, Complex.mul_im,
      Complex.mul_re, Complex.sub_im, Complex.sub_re])
      (by norm_num [Complex.mem_slitPlane_iff, pow_two, Complex.mul_im, Complex.mul_re,
        Complex.sub_im, Complex.sub_re]) quotient_sample_negative

end OSR.Rubi
