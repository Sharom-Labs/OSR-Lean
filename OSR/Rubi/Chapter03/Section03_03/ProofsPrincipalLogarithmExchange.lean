module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.ProofsRegionalLogarithm
import OSR.Rubi.Chapter03.Section03_03.ProofsRule061WithExchangedLogarithm

@[expose] public section
noncomputable section

/-! # Principal values in the exchanged logarithm

The `rewrites` predicate compares the source and replacement on their principal
value domains. It already checks that the replacement has a value where needed.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "A" => rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected
local notation "B" => rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion
private abbrev j (E : HeadInterpretation ℂ) := FieldInterpretation.complex.withHeadInterpretation E
private abbrev p (E : HeadInterpretation ℂ) := PowerExtension.complexWithHeads E
private abbrev ValueDomain E vs := HasValueOffCuts (j E) (p E) PrincipalDomain.complex vs
private abbrev value E env e := evalWithPowers (j E) (p E) env e
private abbrev PrincipalCondition E := ConditionHoldsWithPrincipalValues (j E) (p E) PrincipalDomain.complex
private abbrev w (T : Expr) := Expr.logarithmPower regional061Weight (Expr.var "a") (Expr.var "b") (Expr.var "p") T

private theorem holds_of_equal_nearby {R : CalculusRule} {E : HeadInterpretation ℂ}
    (hshape : R.shape = .antiderivRec) (hx : R.x = "x") (hr : R.result = .var "I1")
    (hi : R.integrals = [("I1", w regional061Target)])
    (hb : R.body = w regional061Source) (he : R.excluded = []) (hc : R.offCutComplex = [])
    (h : ∀ env, (∀ c ∈ R.conditions, PrincipalCondition E env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, ValueDomain E R.varyingVariables (Function.update env "x" v) (w regional061Source)) →
      ∀ᶠ v in 𝓝 t, ValueDomain E R.varyingVariables (Function.update env "x" v) (w regional061Target) ∧
        value E (Function.update env "x" v) (w regional061Source) = value E (Function.update env "x" v) (w regional061Target)) :
    R.HoldsOnDomainOffBranchCuts (j E) (p E) (ValueDomain E R.varyingVariables) (PrincipalCondition E) R.offCutComplex := by
  simp only [CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain, hc, he,
    undefinedOnBranchCutsOf, undefinedAtZerosOf, hshape, hx, hr, hi, hb]
  refine ⟨fun hn => (hn rfl).elim, fun _ _ _ _ _ hm => (List.not_mem_nil hm).elim, ?_⟩
  intro env hcs t hF
  have hnear := h env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hm
    obtain rfl := List.mem_singleton.1 hm
    exact hnear.mono fun _ hv => hv.1
  · refine ⟨Eventually.of_forall fun _ => trivial, ?_⟩
    have hd := hΦ ("I1", w regional061Target) (List.mem_singleton_self _)
    have heq := hnear.self_of_nhds.2
    change HasDerivAt _ (value E (Function.update env "x" t) (w regional061Source)) t
    rw [heq]
    simpa [assignmentWithIntegralValues, evalWithPowers] using hd

/-- The replacement is defined on the complex principal-value domain of the source. -/
theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected_holds_complex :
    (A).HoldsForAllExponentsWithHeads rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected.heads .complex := by
  refine ⟨rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected_holds_off_all_cuts.1,
    fun E hE => holds_of_equal_nearby rfl rfl rfl rfl rfl rfl rfl ?_⟩
  intro env hc t hF
  have hR := reads_rewrites_complex (l := rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrected.heads) List.mem_cons_self hE
  have ht : PrincipalCondition E env (.pred Heads.rewritesSymbol "x" (.args [regional061Source, regional061Target]) .nil) :=
    hc _ List.mem_cons_self
  have hnear := hR _ _ ht.2.2 t ?_
  · filter_upwards [hF, hnear] with v hv hs
    change ValueDomain E ["x"] (Function.update env "x" v) regional061Target ∧
      value E (Function.update env "x" v) regional061Source = value E (Function.update env "x" v) regional061Target at hs
    let ρ := Function.update env "x" v
    let logBase (T : Expr) := ρ "a" + ρ "b" * (j E).ln (value E ρ T)
    have heq : value E ρ regional061Source = value E ρ regional061Target := hs.2
    have hl : (j E).lnDefined (value E ρ regional061Target) := heq ▸ hv.2.1.2.2.2
    have hp : (p E).powDefined (logBase regional061Source) (ρ "p") :=
      hv.2.2.2.resolve_left (by simp [Expr.closed])
    have ebase : logBase regional061Source = logBase regional061Target := by
      dsimp only [logBase]
      rw [heq]
    have hpTarget : (p E).powDefined (logBase regional061Target) (ρ "p") := ebase ▸ hp

    refine ⟨⟨hv.1, ⟨trivial, trivial, hs.1, hl⟩, trivial, Or.inr hpTarget⟩, ?_⟩
    change value E ρ regional061Weight * (p E).pow (logBase regional061Source) (ρ "p") =
      value E ρ regional061Weight * (p E).pow (logBase regional061Target) (ρ "p")
    rw [ebase]
  · filter_upwards [hF] with v hv
    change ValueDomain E ["x"] (Function.update env "x" v) regional061Source
    exact hv.2.1.2.2.1

/-- The same transfer works when the predicate compares only the weighted region. -/
theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion_holds_complex :
    (B).HoldsForAllExponentsWithHeads rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.heads .complex := by
  refine ⟨rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion_holds_off_all_cuts.1,
    fun E hE => holds_of_equal_nearby rfl rfl rfl rfl rfl rfl rfl ?_⟩
  intro env hc t hF
  have hR := reads_rewrites_complex (l := rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingOnRegion.heads) List.mem_cons_self hE
  have ht : PrincipalCondition E env (regionalLogCondition regional061Weight (.var "a") (.var "b") (.var "p")
    regional061Source regional061Target) := hc _ List.mem_cons_self
  have hnear := hR _ _ ht.2.2 t ?_
  · filter_upwards [hnear] with v hv
    change ValueDomain E ["x"] (Function.update env "x" v) (regionalLogProbe _ _ _ _ regional061Target) ∧
      value E (Function.update env "x" v) (regionalLogProbe _ _ _ _ regional061Source) =
        value E (Function.update env "x" v) (regionalLogProbe _ _ _ _ regional061Target) at hv
    refine ⟨⟨hv.1.1.1, hv.1.2.2⟩, ?_⟩
    let ρ := Function.update env "x" v
    have he : value E ρ regional061Weight * value E ρ regional061Source =
        value E ρ regional061Weight * value E ρ regional061Target := by
      simpa [ρ, value, regionalLogProbe, evalWithPowers] using hv.2
    change value E ρ regional061Weight * (p E).pow (ρ "a" + ρ "b" * (j E).ln (value E ρ regional061Source)) (ρ "p") =
      value E ρ regional061Weight * (p E).pow (ρ "a" + ρ "b" * (j E).ln (value E ρ regional061Target)) (ρ "p")
    by_cases hw : value E ρ regional061Weight = 0
    · simp [hw]
    · rw [mul_left_cancel₀ hw he]
  · filter_upwards [hF] with v hv
    change ValueDomain E ["x"] (Function.update env "x" v) (regionalLogProbe _ _ _ _ regional061Source)
    exact ⟨⟨hv.1, hv.2.1.2.2.1⟩, trivial, hv.2⟩

/-- Negative `d`, nonintegral `n`, and a stationary affine base `i`. The written
    varying powers stay in their domains, while `d^n` uses its principal value. -/
noncomputable def negative061Sample (s : String) : ℂ :=
  if s = "d" ∨ s = "K" then -1 else if s = "m" then 2 else if s = "n" then 2⁻¹
  else if s = "e" then Complex.I else if s = "f" ∨ s = "b" then 0 else 1

private abbrev sampleE := regionalLogSampleHeads "u" Set.univ
private abbrev sampleAt (v : ℂ) := Function.update negative061Sample "x" v

private theorem negative_half_power : (-1 : ℂ) ^ (2⁻¹ : ℂ) = Complex.I := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), Complex.log_neg_one]
  convert Complex.exp_pi_div_two_mul_I using 2 <;> ring

private theorem negative061_arguments (v : ℂ) :
    (ValueDomain sampleE ["x"] (sampleAt v) regional061Source ∧ value sampleE (sampleAt v) regional061Source = 1) ∧
    (ValueDomain sampleE ["x"] (sampleAt v) regional061Target ∧ value sampleE (sampleAt v) regional061Target = 1) := by
  have hI : Complex.I ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have hprod : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
  have hI2 : Complex.I ^ (2 : ℂ) = -1 := by rw [Complex.cpow_ofNat, Complex.I_sq]
  simp [ValueDomain, j, p, value, sampleAt, negative061Sample, regional061Source, regional061Target,
    HasValueOffCuts, evalWithPowers, PowerExtension.complexWithHeads, Expr.closed, Expr.variesWith,
    Expr.varList, PrincipalDomain.complex, negative_half_power, hprod, hI2, hI, Complex.cpow_one,
    ← mul_assoc, Complex.I_mul_I]

private theorem negative061_body (v : ℂ) : ValueDomain sampleE ["x"] (sampleAt v) (w regional061Source) := by
  obtain ⟨⟨hs, hval⟩, -⟩ := negative061_arguments v
  have hw : ValueDomain sampleE ["x"] (sampleAt v) regional061Weight := by
    simp [ValueDomain, j, sampleE, sampleAt, regional061Weight, regionalLogSampleHeads, HasValueOffCuts,
      ArgumentsHaveValuesOffCuts, FieldInterpretation.withHeadInterpretation, evalArgumentsWithPowers,
      evalWithPowers]
  refine ⟨hw, ⟨trivial, trivial, hs, ?_⟩, trivial, Or.inr ?_⟩
  · change value sampleE (sampleAt v) regional061Source ≠ 0
    simp [hval]
  · change (p sampleE).powDefined (1 + 0 * (j sampleE).ln (value sampleE (sampleAt v) regional061Source)) 1
    simp [p, PowerExtension.complexWithHeads]

private theorem negative061_target (v : ℂ) : ValueDomain sampleE ["x"] (sampleAt v) (w regional061Target) := by
  obtain ⟨-, ⟨hs, hval⟩⟩ := negative061_arguments v
  refine ⟨(negative061_body v).1, ⟨trivial, trivial, hs, ?_⟩, trivial, Or.inr ?_⟩
  · change value sampleE (sampleAt v) regional061Target ≠ 0
    simp [hval]
  · change (p sampleE).powDefined (1 + 0 * (j sampleE).ln (value sampleE (sampleAt v) regional061Target)) 1
    simp [p, PowerExtension.complexWithHeads]

private theorem negative061_corrected_condition : PrincipalCondition sampleE negative061Sample
    (.pred Heads.rewritesSymbol "x" (.args [regional061Source, regional061Target]) .nil) := by
  refine ⟨trivial, ⟨⟨0, (negative061_arguments 0).1.1⟩, ⟨0, (negative061_arguments 0).2.1⟩, trivial⟩, ?_⟩
  apply (regionalLogSampleHeads_admits "u" Set.univ _ List.mem_cons_self _ rfl _ _).2
  intro t _
  exact Eventually.of_forall fun v => ⟨(negative061_arguments v).2.1,
    (negative061_arguments v).1.2.trans (negative061_arguments v).2.2.symm⟩

private theorem negative061_regional_condition : PrincipalCondition sampleE negative061Sample
    (regionalLogCondition regional061Weight (.var "a") (.var "b") (.var "p") regional061Source regional061Target) := by
  have hS v : ValueDomain sampleE ["x"] (sampleAt v) (regionalLogProbe _ _ _ _ regional061Source) :=
    ⟨⟨(negative061_body v).1, (negative061_arguments v).1.1⟩, trivial, (negative061_body v).2⟩
  have hT v : ValueDomain sampleE ["x"] (sampleAt v) (regionalLogProbe _ _ _ _ regional061Target) :=
    ⟨⟨(negative061_target v).1, (negative061_arguments v).2.1⟩, trivial, (negative061_target v).2⟩
  refine ⟨trivial, ⟨⟨0, hS 0⟩, ⟨0, hT 0⟩, trivial⟩, ?_⟩
  apply (regionalLogSampleHeads_admits "u" Set.univ _ List.mem_cons_self _ rfl _ _).2
  intro t _
  refine Eventually.of_forall fun v => ⟨hT v, ?_⟩
  change value sampleE (sampleAt v) (regionalLogProbe _ _ _ _ regional061Source) =
    value sampleE (sampleAt v) (regionalLogProbe _ _ _ _ regional061Target)
  have he := (negative061_arguments v).1.2.trans (negative061_arguments v).2.2.symm
  simp only [value, regionalLogProbe, evalWithPowers, Int.cast_zero, zero_mul, add_zero] at he ⊢
  rw [he]

/-- Both predicates admit an instance with `d = -1` and `n = 1/2`. -/
theorem negative_affine_log_exchange_instance :
    let E := regionalLogSampleHeads "u" Set.univ
    (∀ c ∈ (A).conditions, ConditionHoldsWithPrincipalValues
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex negative061Sample c) ∧
    (∀ c ∈ (B).conditions, ConditionHoldsWithPrincipalValues
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex negative061Sample c) ∧
    (∀ᶠ v : ℂ in 𝓝 0, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex (A).varyingVariables
        (Function.update negative061Sample "x" v) (A).body) := by
  refine ⟨?_, ?_, Eventually.of_forall negative061_body⟩
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    exact negative061_corrected_condition
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    exact negative061_regional_condition

end OSR.Rubi
