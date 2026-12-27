module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03.RegionalLogarithms
public import OSR.Rubi.Chapter03.Section03_03.StatedRule061WithExchangedLogarithm

@[expose] public section
noncomputable section

/-! # Exchange the logarithm of a nested power on a complex region -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def regional061Weight : Expr := .fn "u" (.args [(.var "x")])

def regional061Source : Expr := .app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.var "n"))

def regional061Target : Expr := .app2 .mul (.app2 .mul (.var "K") (.pow (.var "d") (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.var "m") (.var "n")))

/-- The correction factor is fixed only on the domain of the partial weight. -/
def rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion : CalculusRule := { rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected with
  id := "integration.rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion"
  conditions := [regionalLogCondition regional061Weight (.var "a") (.var "b") (.var "p") regional061Source regional061Target]
  description := "Normalize the logarithm argument on the region of definition of u" }

def rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.heads : List HeadSemantics := [Heads.rewrites]

theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion_holds_off_all_cuts :
    rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.HoldsOffAllCutsWithHeads rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.rewrites, rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.heads], fun E hE => ?_⟩
  exact regional_log_reduction (reads_rewrites_complex List.mem_cons_self hE) regional061Weight (.var "a") (.var "b") (.var "p") regional061Source regional061Target

open OSR.Calculus in
/-- `rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.withConstantsOffCut with id := "integration.rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegionWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegionWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.heads

theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.heads] <;> decide) rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion_holds_off_all_cuts

/-- The affine base of the nested power. -/
def regional061Z (env : String → ℂ) (z : ℂ) : ℂ := env "e" + env "f" * z

/-- Choose the normalization at the center of the chart. -/
def regional061Factor (env : String → ℂ) (t : ℂ) : ℂ :=
  env "c" * ((env "d" * regional061Z env t ^ env "m") ^ env "n" *
    (env "d" ^ env "n" * regional061Z env t ^ (env "m" * env "n"))⁻¹)

private theorem regional061_chart (env : String → ℂ) (t : ℂ) (hd : env "d" ≠ 0)
    (hz : regional061Z env t ∈ Complex.slitPlane)
    (hp : env "d" * regional061Z env t ^ env "m" ∈ Complex.slitPlane) :
    ∃ U : Set ℂ, IsOpen U ∧ t ∈ U ∧ ∀ z ∈ U,
      regional061Z env z ∈ Complex.slitPlane ∧
      regional061Factor env t * env "d" ^ env "n" * regional061Z env z ^ (env "m" * env "n") =
        env "c" * (env "d" * regional061Z env z ^ env "m") ^ env "n" := by
  have cz : ContinuousAt (regional061Z env) t := continuousAt_const.add (continuousAt_const.mul continuousAt_id)
  have h := power_factor_eventually_const (env "m") (env "n") hd cz hz hp
  have H : ∀ᶠ z in 𝓝 t, regional061Z env z ∈ Complex.slitPlane ∧
      regional061Factor env t * env "d" ^ env "n" * regional061Z env z ^ (env "m" * env "n") =
        env "c" * (env "d" * regional061Z env z ^ env "m") ^ env "n" := by
    filter_upwards [cz.eventually (Complex.isOpen_slitPlane.mem_nhds hz), h] with z hz' he
    refine ⟨hz', ?_⟩
    have hd' : env "d" ^ env "n" ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hd]
    have hz0 : regional061Z env z ^ (env "m" * env "n") ≠ 0 := by
      simp [Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hz']
    rw [regional061Factor, ← he, mul_inv_rev]
    field_simp
  obtain ⟨U, hSub, hOpen, ht⟩ := mem_nhds_iff.1 H
  exact ⟨U, hOpen, ht, hSub⟩

/-- On an open chart around the center, the same K works for any partial weight supported
there for which the source has a value. In particular the weight may vanish at the center. -/
theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion_coverage (env : String → ℂ) (t : ℂ)
    (hd : env "d" ∈ Complex.slitPlane ∨ env "d" ≠ 0 ∧ ∃ k : ℤ, env "n" = k)
    (hz : regional061Z env t ∈ Complex.slitPlane)
    (hp : env "d" * regional061Z env t ^ env "m" ∈ Complex.slitPlane) :
    ∃ U : Set ℂ, IsOpen U ∧ t ∈ U ∧
    ∀ (E : HeadInterpretation ℂ), E.Admits HeadSemantics.complex rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.heads →
      (∀ z, E.fnDefined "u" [z] → z ∈ U) →
      (∃ z, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update (Function.update env "K" (regional061Factor env t)) "x" z)
        rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.body) →
      ∀ condition ∈ rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
          (PowerExtension.complexWithHeads E) (Function.update env "K" (regional061Factor env t)) condition := by
  obtain ⟨U, hOpen, ht, hU⟩ := regional061_chart env t (hd.elim Complex.slitPlane_ne_zero And.left) hz hp
  refine ⟨U, hOpen, ht, fun E hE hw hne condition hc => ?_⟩
  obtain rfl : condition = regionalLogCondition regional061Weight (.var "a") (.var "b") (.var "p") regional061Source regional061Target := List.mem_singleton.1 hc
  refine regional_log_condition_of_chart hE (U := U) (fun z hz => hw z ?_) hne (fun z hz _ => ?_)
  · simpa [regional061Weight, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
      evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation] using hz
  obtain ⟨hz', he⟩ := hU z hz
  refine ⟨?_, ?_⟩
  · simp [regional061Target, DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads,
      Expr.closed, Function.update, hd]
    exact Or.inl hz'
  · simpa [regional061Source, regional061Target, evalWithPowers, PowerExtension.complexWithHeads,
      Function.update, regional061Z] using he

/-! ## A witness in each of two charts -/

def nestedSample (k : String) : ℂ :=
  if k ∈ ["f", "c", "a", "p"] then 1 else if k = "d" then Complex.I
  else if k = "m" then 2 else if k = "n" then 2⁻¹ else 0

private theorem nested_sample_factor (z : ℂ) :
    regional061Factor nestedSample z =
      ((regionalHalfI * z) ^ (2 : ℕ)) ^ (2⁻¹ : ℂ) * (regionalHalfI * z)⁻¹ := by
  simp [regional061Factor, regional061Z, nestedSample, mul_pow, regional_half_i_sq, regional_half_i]

private theorem nested_sample_positive : regional061Factor nestedSample 1 = 1 := by
  rw [nested_sample_factor 1, mul_one, regional_half_i_sq, regional_half_i]
  apply mul_inv_cancel₀
  rw [← regional_half_i]
  simp [Complex.cpow_eq_zero_iff, Complex.I_ne_zero]

abbrev nestedNegative : ℂ := 1 + 2 * Complex.I

private theorem nested_sample_negative : regional061Factor nestedSample nestedNegative = -1 := by
  have hprod : (regionalHalfI * nestedNegative).re < 0 := by
    rw [regionalHalfI, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_re, Complex.mul_im]
    simp [nestedNegative, Complex.mul_re, Complex.mul_im]
  have h0 : regionalHalfI * nestedNegative ≠ 0 := by
    intro h
    simp [h] at hprod
  rw [nested_sample_factor, regional_half_of_sq_of_neg_re hprod,
    neg_mul, mul_inv_cancel₀ h0]

def NestedSampleInstance (t K : ℂ) : Prop :=
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.heads ∧
      (∀ c ∈ rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.conditions, ConditionHoldsWithPowers
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update nestedSample "K" K) c) ∧
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update (Function.update nestedSample "K" K) "x" t)
        rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.body

private theorem nested_sample_instance (t : ℂ) {K : ℂ}
    (hz : t ∈ Complex.slitPlane) (hp : Complex.I * t ^ (2 : ℕ) ∈ Complex.slitPlane)
    (hK : regional061Factor nestedSample t = K) : NestedSampleInstance t K := by
  have hI : Complex.I ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  obtain ⟨U, _, ht, hU⟩ := rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion_coverage
    nestedSample t (Or.inl (by simpa [nestedSample] using hI))
    (by simpa [regional061Z, nestedSample] using hz)
    (by simpa [regional061Z, nestedSample] using hp)
  rw [hK] at hU
  let E := regionalLogSampleHeads "u" U
  have hE : E.Admits HeadSemantics.complex rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.heads := regionalLogSampleHeads_admits _ _
  have hD : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update (Function.update nestedSample "K" K) "x" t)
      rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.body := by
    change DefinedWithPowers _ _ _ (.logarithmPower regional061Weight (.var "a") (.var "b") (.var "p") regional061Source)
    dsimp [E]
    simp [regional061Weight, regional061Source, Expr.logarithmPower, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      Function.update, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, regionalLogSampleHeads, nestedSample, ht, hz, hp,
      Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hz, Complex.I_ne_zero]
  exact ⟨E, hE, hU E hE (fun z h => by obtain ⟨_, y, hy, he⟩ := h; rwa [List.singleton_inj.mp he]) ⟨t, hD⟩, hD⟩

/-- The same parameters need `K = 1` in one chart and `K = -1` in the other. -/
theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion_instance :
    NestedSampleInstance 1 1 ∧ NestedSampleInstance nestedNegative (-1) := by
  constructor
  · exact nested_sample_instance 1 (by simp [Complex.mem_slitPlane_iff])
      (by simp [Complex.mem_slitPlane_iff]) nested_sample_positive
  · exact nested_sample_instance _ (by norm_num [Complex.mem_slitPlane_iff, Complex.add_re, Complex.mul_re])
      (by norm_num [Complex.mem_slitPlane_iff, pow_two, Complex.mul_im, Complex.mul_re,
        Complex.add_im, Complex.add_re]) nested_sample_negative

end OSR.Rubi
