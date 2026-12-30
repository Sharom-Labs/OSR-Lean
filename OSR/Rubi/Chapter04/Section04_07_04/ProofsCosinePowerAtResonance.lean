module

public import OSR.Rubi.Chapter04.Section04_07_04.ProofsCosinePowerMatchedFrequency
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At the written resonant order, use a logarithm of the absolute cosine base. -/
def rubi04_07_04Rule053CosPowerTimesSinClosedFormAtOrderMinusOne : CalculusRule :=
  { rubi04_07_04Rule053CosPowerTimesSinClosedForm with
    id := "integration.rubi04_07_04Rule053CosPowerTimesSinClosedFormAtOrderMinusOne"
    conditions := [.eq (.var "m") (.int (-1)), .eq (.var "d") (.var "b"),
      .eq (.var "c") (.var "a"), .ne (.var "b") (.int 0)]
    result := .app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.var "e")
      (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
      (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.int (-1))) }

theorem rubi04_07_04Rule053CosPowerTimesSinClosedFormAtOrderMinusOne_holds_real :
    rubi04_07_04Rule053CosPowerTimesSinClosedFormAtOrderMinusOne.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_07_04Rule053CosPowerTimesSinClosedFormAtOrderMinusOne] at hc hF ⊢
  slope_values [rubi04_07_04Rule053CosPowerTimesSinClosedForm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨hm, hd, hc, hb⟩ := hc
  subst m d c
  let u := fun x : ℝ => a + b * x
  let Z := fun x : ℝ => e * Real.cos (u x)
  have hu : HasDerivAt u b t := by
    simpa only [u, id_eq, mul_one] using ((hasDerivAt_id t).const_mul b).const_add a
  have hZ : HasDerivAt Z (e * (-Real.sin (u t) * b)) t :=
    ((Real.hasDerivAt_cos (u t)).comp t hu).const_mul e
  have hzF : ∀ᶠ v in 𝓝 t, Z v ≠ 0 := hF.mono fun v hv => by
    exact InterpretationLaws.real.pow.ne_zero _ (-1) hv
  have hz := hzF.self_of_nhds
  have he : e ≠ 0 := left_ne_zero_of_mul hz
  refine ⟨fun v => Real.log (Z v) * (-b * e)⁻¹, (Z t)⁻¹ * Real.sin (u t), ?_, ?_, ?_⟩
  · refine (((Real.hasDerivAt_log hz).comp t hZ).mul_const _).congr_deriv ?_
    field_simp [hb, he, hz]
  · change (Z t) ^ (-1 : ℝ) * Real.sin (u t) = _
    rw [Real.rpow_neg_one]
  · filter_upwards [hzF] with v hv
    simp only [FieldInterpretation.real, neg_one_mul]
    change ((True ∧ 0 < |Z v|) ∧ (-b * e) ≠ 0) ∧ Real.log |Z v| * (-b * e)⁻¹ = _
    exact ⟨⟨⟨trivial, abs_pos.mpr hv⟩, mul_ne_zero (neg_ne_zero.mpr hb) he⟩, by rw [Real.log_abs]⟩

private def cosineResonanceEnv (s : String) : ℝ :=
  if s = "m" then -1 else if s = "a" ∨ s = "c" then 0 else 1

private theorem cosine_resonance_source :
    ∀ᶠ v in 𝓝 (0 : ℝ),
      DefinedWithPowers FieldInterpretation.real PowerExtension.real
        (Function.update cosineResonanceEnv "x" v) rubi04_07_04Rule053CosPowerTimesSinClosedForm.body := by
  have hv : ∀ᶠ v : ℝ in 𝓝 (0 : ℝ), 0 < Real.cos v :=
    (Real.continuous_cos.continuousAt (x := 0)).preimage_mem_nhds (Ioi_mem_nhds (by simp))
  filter_upwards [hv] with v hv
  norm_num [rubi04_07_04Rule053CosPowerTimesSinClosedForm, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, cosineResonanceEnv, Function.update, hv,
    hv.ne', intValue?_eq_some_iff]

/-- At a stationary zero sine phase the integrand is zero on its original domain. -/
def rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroSinePhase : CalculusRule :=
  { rubi04_07_04Rule053CosPowerTimesSinClosedForm with
    id := "integration.rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroSinePhase"
    conditions := [.eq (.var "c") (.int 0), .eq (.var "d") (.int 0)]
    result := .int 0 }

private theorem cosine_zero_phase_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hsin : I.sin 0 = 0) :
    AntiderivativeHoldsForAllExponents I P "x"
      rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroSinePhase.conditions
      rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroSinePhase.body
      rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroSinePhase.result := by
  refine L.antiderivative_holds_near_point fun env hc t _ => ?_
  slope_values [rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroSinePhase] at hc ⊢
  refine ⟨fun _ => 0, 0, hasDerivAt_const t 0, ?_, .of_forall fun _ => rfl⟩
  slope_values [rubi04_07_04Rule053CosPowerTimesSinClosedForm]
  rw [hc.1, hc.2, zero_mul, add_zero, hsin, mul_zero]

theorem rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroSinePhase_holds_real :
    rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroSinePhase.HoldsForAllExponents .real :=
  cosine_zero_phase_of_laws InterpretationLaws.real Real.sin_zero

theorem rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroSinePhase_holds_complex :
    rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroSinePhase.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| cosine_zero_phase_of_laws InterpretationLaws.complex Complex.sin_zero

/-- At order zero the cosine power can be left unchanged in the source and evaluated as one. -/
def rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroOrder : CalculusRule :=
  { rubi04_07_04Rule053CosPowerTimesSinClosedForm with
    id := "integration.rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroOrder"
    conditions := [.eq (.var "m") (.int 0), .ne (.var "d") (.int 0)]
    result := .app2 .mul (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
      (.pow (.app2 .mul (.int (-1)) (.var "d")) (.int (-1))) }

private theorem cosine_zero_order_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (pow_zero : ∀ z, P.pow z 0 = 1) :
    AntiderivativeHoldsForAllExponents I P "x"
      rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroOrder.conditions
      rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroOrder.body
      rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroOrder.result := by
  refine L.antiderivative_holds_near_point fun env hc t _ => ?_
  slope_values [rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroOrder] at hc ⊢
  obtain ⟨hm, hd⟩ := hc
  let u := fun x : K => env "c" + env "d" * x
  have hu : HasDerivAt u (env "d") t := by
    simpa only [u, id_eq, mul_one] using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
  refine ⟨fun v => I.cos (u v) * (-env "d")⁻¹, I.sin (u t), ?_, ?_, ?_⟩
  · refine (((L.fn.cos (u t)).comp t hu).mul_const _).congr_deriv ?_
    field_simp
  · slope_values [rubi04_07_04Rule053CosPowerTimesSinClosedForm]
    rw [hm, pow_zero, one_mul]
  · refine .of_forall fun v => ⟨?_, ?_⟩
    · simpa only [neg_one_mul, neg_ne_zero] using hd
    · rw [neg_one_mul]

theorem rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroOrder_holds_real :
    rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroOrder.HoldsForAllExponents .real :=
  cosine_zero_order_of_laws InterpretationLaws.real Real.rpow_zero

theorem rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroOrder_holds_complex :
    rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| cosine_zero_order_of_laws InterpretationLaws.complex Complex.cpow_zero


/-- The 4.16.1 pattern and tests do not include standalone nonzero tests. -/
def rubi04_07_04Rule053CosPowerTimesSinClosedFormAsPrinted : CalculusRule :=
  { rubi04_07_04Rule053CosPowerTimesSinClosedForm with
    id := "integration.rubi04_07_04Rule053CosPowerTimesSinClosedFormAsPrinted"
    conditions := rubi04_07_04Rule053CosPowerTimesSinClosedForm.conditions.take 2 }

/-- The resonance also refutes the faithful source with only the printed tests. -/
theorem rubi04_07_04Rule053CosPowerTimesSinClosedFormAsPrinted_not_holds_real :
    ¬ rubi04_07_04Rule053CosPowerTimesSinClosedFormAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_closed_form_undefined
    (r := rubi04_07_04Rule053CosPowerTimesSinClosedFormAsPrinted)
    rfl cosineResonanceEnv 0 ?_ cosine_resonance_source ?_
  · intro c hc
    simp only [rubi04_07_04Rule053CosPowerTimesSinClosedFormAsPrinted,
      rubi04_07_04Rule053CosPowerTimesSinClosedForm, List.take_succ_cons, List.take_zero,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h <;> subst c <;>
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        PowerExtension.real, cosineResonanceEnv, intValue?_eq_some_iff]
  · norm_num [rubi04_07_04Rule053CosPowerTimesSinClosedFormAsPrinted,
      rubi04_07_04Rule053CosPowerTimesSinClosedForm, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, cosineResonanceEnv, Function.update, intValue?_eq_some_iff]

local notation "written" => rubi04_07_04Rule053CosPowerTimesSinClosedFormAsPrinted
local notation "minusOne" => rubi04_07_04Rule053CosPowerTimesSinClosedFormAtOrderMinusOne
local notation "zeroPhase" => rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroSinePhase
local notation "zeroOrder" => rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroOrder
local notation "ordinary" => rubi04_07_04Rule053CosPowerTimesSinClosedFormMatchedFrequency

/-- Separate the ordinary, zero-frequency, zero-order and logarithmic cases. -/
theorem rubi04_07_04Rule053CosPowerTimesSinClosedFormAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants written [] [minusOne, zeroPhase, zeroOrder, ordinary] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨rfl, rfl, rfl⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨rfl, rfl, rfl⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨rfl, rfl, rfl⟩
    obtain rfl := List.mem_singleton.mp hv
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨HeadInterpretation.none, cosineResonanceEnv, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · intro c hc
      simp only [rubi04_07_04Rule053CosPowerTimesSinClosedFormAsPrinted, rubi04_07_04Rule053CosPowerTimesSinClosedForm, List.take_succ_cons,
        List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h <;> subst c <;>
        norm_num [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
          PowerExtension.real, cosineResonanceEnv, intValue?_eq_some_iff]
    · exact cosine_resonance_source
  · intro E _ env t ht
    have hc := ht.1
    norm_num [rubi04_07_04Rule053CosPowerTimesSinClosedFormAsPrinted, rubi04_07_04Rule053CosPowerTimesSinClosedForm, CoverageReading.real,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
      intValue?_eq_some_iff] at hc
    obtain ⟨hphase, hb, hfreq⟩ := hc
    have hb : env "b" ≠ 0 := by rcases hb with h | h | ⟨h, _⟩; exacts [h, h.ne', h]
    rw [Real.rpow_neg_one] at hfreq
    have hdEq : env "d" = |env "m" + 2| * env "b" := (mul_inv_eq_iff_eq_mul₀ hb).mp hfreq
    by_cases hd : env "d" = 0
    · have hc : env "c" = 0 := (mul_eq_zero.mp (by simpa [hd] using hphase)).resolve_left hb
      refine ⟨zeroPhase, by simp, ?_, ht.2⟩
      simp [rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroSinePhase, CoverageReading.real,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hc, hd]
    by_cases hm : env "m" = 0
    · refine ⟨zeroOrder, by simp, ?_, ht.2⟩
      simp [rubi04_07_04Rule053CosPowerTimesSinClosedFormAtZeroOrder, CoverageReading.real,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hm, hd]
    by_cases hres : env "m" = -1
    · have hdb : env "d" = env "b" := by rw [hdEq, hres]; norm_num
      have hca : env "c" = env "a" := by
        apply mul_left_cancel₀ hb
        rw [hdb] at hphase
        linear_combination hphase
      refine ⟨minusOne, by simp, ?_, ht.2⟩
      simp [rubi04_07_04Rule053CosPowerTimesSinClosedFormAtOrderMinusOne, CoverageReading.real,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hres, hdb, hca, hb,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
    · have hF := ht.2.self_of_nhds
      have K := PowerDerivativeLaws.realWithHeads E
      have hp : (PowerExtension.realWithHeads E).powDefined
          (env "e" * Real.cos (env "a" + env "b" * t)) (env "m") := by
        simpa [rubi04_07_04Rule053CosPowerTimesSinClosedFormAsPrinted,
          rubi04_07_04Rule053CosPowerTimesSinClosedForm, CoverageReading.real, DefinedWithPowers,
          evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
          Function.update] using hF
      have he : env "e" ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hp)
      have hsq : env "d" ^ 2 = (env "b" * (env "m" + 2)) ^ 2 := by
        rw [hdEq, mul_pow, sq_abs, mul_comm, ← mul_pow]
      refine ⟨ordinary, by simp, ?_, ht.2⟩
      norm_num [rubi04_07_04Rule053CosPowerTimesSinClosedFormMatchedFrequency, CoverageReading.real,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
        intValue?_eq_some_iff, K.pow_two, hsq, hphase, hb, hd, he, hm, hres]

end OSR.Rubi
