module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedConstantFactor
import OSR.Rubi.Chapter05.Section05_01_05.ProofsConstantFactor
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.PowerScaleOnRealSource

@[expose] public section

/-! The quadratic factor of the real source forces the constant-scale condition.
This also covers integer powers on the negative-scale branch. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Drop the independent test on the scale; its needed alternative follows on the source. -/
def rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource : CalculusRule := { rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting with
  id := "integration.rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:39"
  conditions := rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.conditions.eraseIdx 1 }

noncomputable def rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource.heads : List HeadSemantics := rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.heads

theorem rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource_holds_real : rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource.HoldsForAllExponentsWithHeads rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource.heads .real := by
  obtain ⟨hh, hp⟩ := rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real
  refine ⟨hh, fun E he env hc x hf => ?_⟩
  have hF := hf.self_of_nhds
  have hprop := (hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0))
    (by simp [rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource, rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, List.eraseIdx])).2.2
  simp only [evalWithPowers, Int.cast_ofNat, Int.cast_zero] at hprop
  rw [show (PowerExtension.realWithHeads E).pow (env "c") 2 = env "c" ^ 2 from Real.rpow_two _] at hprop
  simp only [rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource] at hF
  slope_values [rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting] at hF
  rw [show (PowerExtension.realWithHeads E).pow x 2 = x ^ 2 from Real.rpow_two x] at hF
  have hpower : (PowerExtension.realWithHeads E).powDefined (env "d" + env "e" * x ^ 2) (env "p") := by
    exact hF.1.2.2
  have ha : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arcsin (env "c" * x) := hF.2.1
  change -1 ≤ env "c" * x ∧ env "c" * x ≤ 1 at ha
  have hv : 0 ≤ (1 - env "c" * x) * (1 + env "c" * x) := mul_nonneg (by linarith [ha.2]) (by linarith [ha.1])
  have eqv : env "d" + env "e" * x ^ 2 = env "d" * ((1 - env "c" * x) * (1 + env "c" * x)) := by
    linear_combination x^2 * hprop
  rw [eqv] at hpower
  have hscale := integer_power_or_scale_pos_of_defined E hv hpower
  exact hp E he env (fun c hm => by
    simp only [rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hc _ (by simp [rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource, rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, List.eraseIdx])
    · rcases hscale with ⟨k, hk⟩ | hd
      · exact .inl ⟨trivial, k, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 hk⟩
      · exact .inr ⟨trivial, hd⟩
    · exact hc _ (by simp [rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource, rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, List.eraseIdx])
    · exact hc _ (by simp [rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource, rubi05_01_05Rule039LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, List.eraseIdx])) x hf

/-- Drop the independent test on the scale; its needed alternative follows on the source. -/
def rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource : CalculusRule := { rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting with
  id := "integration.rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:40"
  conditions := rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.conditions.eraseIdx 1 }

noncomputable def rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource.heads : List HeadSemantics := rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.heads

theorem rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource_holds_real : rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource.HoldsForAllExponentsWithHeads rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource.heads .real := by
  obtain ⟨hh, hp⟩ := rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_real
  refine ⟨hh, fun E he env hc x hf => ?_⟩
  have hF := hf.self_of_nhds
  have hprop := (hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0))
    (by simp [rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource, rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, List.eraseIdx])).2.2
  simp only [evalWithPowers, Int.cast_ofNat, Int.cast_zero] at hprop
  rw [show (PowerExtension.realWithHeads E).pow (env "c") 2 = env "c" ^ 2 from Real.rpow_two _] at hprop
  simp only [rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource] at hF
  slope_values [rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting] at hF
  rw [show (PowerExtension.realWithHeads E).pow x 2 = x ^ 2 from Real.rpow_two x] at hF
  have hpower : (PowerExtension.realWithHeads E).powDefined (env "d" + env "e" * x ^ 2) (env "p") := by
    exact hF.1.2.2
  have ha : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arccos (env "c" * x) := hF.2.1
  change -1 ≤ env "c" * x ∧ env "c" * x ≤ 1 at ha
  have hv : 0 ≤ (1 - env "c" * x) * (1 + env "c" * x) := mul_nonneg (by linarith [ha.2]) (by linarith [ha.1])
  have eqv : env "d" + env "e" * x ^ 2 = env "d" * ((1 - env "c" * x) * (1 + env "c" * x)) := by
    linear_combination x^2 * hprop
  rw [eqv] at hpower
  have hscale := integer_power_or_scale_pos_of_defined E hv hpower
  exact hp E he env (fun c hm => by
    simp only [rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hc _ (by simp [rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource, rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, List.eraseIdx])
    · rcases hscale with ⟨k, hk⟩ | hd
      · exact .inl ⟨trivial, k, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 hk⟩
      · exact .inr ⟨trivial, hd⟩
    · exact hc _ (by simp [rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource, rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, List.eraseIdx])
    · exact hc _ (by simp [rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource, rubi05_01_05Rule040LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, List.eraseIdx])) x hf

/-- Drop the independent test on the scale; its needed alternative follows on the source. -/
def rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource : CalculusRule := { rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting with
  id := "integration.rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:43"
  conditions := rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.conditions.eraseIdx 1 }

noncomputable def rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource.heads : List HeadSemantics := rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.heads

theorem rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource_holds_real : rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource.HoldsForAllExponentsWithHeads rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource.heads .real := by
  obtain ⟨hh, hp⟩ := rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real
  refine ⟨hh, fun E he env hc x hf => ?_⟩
  have hF := hf.self_of_nhds
  have hprop := (hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0))
    (by simp [rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource, rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, List.eraseIdx])).2.2
  simp only [evalWithPowers, Int.cast_ofNat, Int.cast_zero] at hprop
  rw [show (PowerExtension.realWithHeads E).pow (env "c") 2 = env "c" ^ 2 from Real.rpow_two _] at hprop
  simp only [rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource] at hF
  slope_values [rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting] at hF
  rw [show (PowerExtension.realWithHeads E).pow x 2 = x ^ 2 from Real.rpow_two x] at hF
  have hpower : (PowerExtension.realWithHeads E).powDefined (env "d" + env "e" * x ^ 2) (env "p") := by
    exact hF.1.2.2
  have ha : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arcsin (env "c" * x) := hF.2.1
  change -1 ≤ env "c" * x ∧ env "c" * x ≤ 1 at ha
  have hv : 0 ≤ (1 - env "c" * x) * (1 + env "c" * x) := mul_nonneg (by linarith [ha.2]) (by linarith [ha.1])
  have eqv : env "d" + env "e" * x ^ 2 = env "d" * ((1 - env "c" * x) * (1 + env "c" * x)) := by
    linear_combination x^2 * hprop
  rw [eqv] at hpower
  have hscale := integer_power_or_scale_pos_of_defined E hv hpower
  exact hp E he env (fun c hm => by
    simp only [rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hc _ (by simp [rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource, rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, List.eraseIdx])
    · rcases hscale with ⟨k, hk⟩ | hd
      · exact .inl ⟨trivial, k, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 hk⟩
      · exact .inr ⟨trivial, hd⟩
    · exact hc _ (by simp [rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource, rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, List.eraseIdx])
    · exact hc _ (by simp [rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewritingOnRealSource, rubi05_01_05Rule043LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, List.eraseIdx])) x hf

/-- Drop the independent test on the scale; its needed alternative follows on the source. -/
def rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource : CalculusRule := { rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting with
  id := "integration.rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:44"
  conditions := rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.conditions.eraseIdx 1 }

noncomputable def rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource.heads : List HeadSemantics := rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.heads

theorem rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource_holds_real : rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource.HoldsForAllExponentsWithHeads rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource.heads .real := by
  obtain ⟨hh, hp⟩ := rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_real
  refine ⟨hh, fun E he env hc x hf => ?_⟩
  have hF := hf.self_of_nhds
  have hprop := (hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0))
    (by simp [rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource, rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, List.eraseIdx])).2.2
  simp only [evalWithPowers, Int.cast_ofNat, Int.cast_zero] at hprop
  rw [show (PowerExtension.realWithHeads E).pow (env "c") 2 = env "c" ^ 2 from Real.rpow_two _] at hprop
  simp only [rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource] at hF
  slope_values [rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting] at hF
  rw [show (PowerExtension.realWithHeads E).pow x 2 = x ^ 2 from Real.rpow_two x] at hF
  have hpower : (PowerExtension.realWithHeads E).powDefined (env "d" + env "e" * x ^ 2) (env "p") := by
    exact hF.1.2.2
  have ha : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arccos (env "c" * x) := hF.2.1
  change -1 ≤ env "c" * x ∧ env "c" * x ≤ 1 at ha
  have hv : 0 ≤ (1 - env "c" * x) * (1 + env "c" * x) := mul_nonneg (by linarith [ha.2]) (by linarith [ha.1])
  have eqv : env "d" + env "e" * x ^ 2 = env "d" * ((1 - env "c" * x) * (1 + env "c" * x)) := by
    linear_combination x^2 * hprop
  rw [eqv] at hpower
  have hscale := integer_power_or_scale_pos_of_defined E hv hpower
  exact hp E he env (fun c hm => by
    simp only [rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hc _ (by simp [rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource, rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, List.eraseIdx])
    · rcases hscale with ⟨k, hk⟩ | hd
      · exact .inl ⟨trivial, k, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 hk⟩
      · exact .inr ⟨trivial, hd⟩
    · exact hc _ (by simp [rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource, rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, List.eraseIdx])
    · exact hc _ (by simp [rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewritingOnRealSource, rubi05_01_05Rule044LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, List.eraseIdx])) x hf

end OSR.Rubi
