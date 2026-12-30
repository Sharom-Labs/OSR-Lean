module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedConstantFactor
import OSR.Rubi.Chapter07.Section07_01_05.ProofsConstantFactor
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.PowerScaleOnRealSource

@[expose] public section

/-! The quadratic factor of the real source forces the constant-scale condition.
This also covers integer powers on the negative-scale branch. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Drop the independent test on the scale; its needed alternative follows on the source. -/
def rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource : CalculusRule := { rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting with
  id := "integration.rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m:20"
  conditions := rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.conditions.eraseIdx 1 }

noncomputable def rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource.heads : List HeadSemantics := rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads

theorem rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource_holds_real : rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource.HoldsForAllExponentsWithHeads rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource.heads .real := by
  obtain ⟨hh, hp⟩ := rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real
  refine ⟨hh, fun E he env hc x hf => ?_⟩
  have hF := hf.self_of_nhds
  have hprop := (hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")))
    (by simp [rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource, rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, List.eraseIdx])).2.2
  simp only [evalWithPowers, Int.cast_ofNat, Int.cast_zero] at hprop
  rw [show (PowerExtension.realWithHeads E).pow (env "c") 2 = env "c" ^ 2 from Real.rpow_two _] at hprop
  simp only [rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource] at hF
  slope_values [rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting] at hF
  rw [show (PowerExtension.realWithHeads E).pow x 2 = x ^ 2 from Real.rpow_two x] at hF
  have hpower : (PowerExtension.realWithHeads E).powDefined (env "d" + env "e" * x ^ 2) (env "p") := by
    exact hF.1.2.2
  have hv : 0 ≤ 1 + (env "c" * x) ^ 2 := by positivity
  have eqv : env "d" + env "e" * x ^ 2 = env "d" * (1 + (env "c" * x) ^ 2) := by rw [hprop]; ring
  rw [eqv] at hpower
  have hscale := integer_power_or_scale_pos_of_defined E hv hpower
  exact hp E he env (fun c hm => by
    simp only [rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hc _ (by simp [rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource, rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, List.eraseIdx])
    · rcases hscale with ⟨k, hk⟩ | hd
      · exact .inl ⟨trivial, k, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 hk⟩
      · exact .inr ⟨trivial, hd⟩
    · exact hc _ (by simp [rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource, rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, List.eraseIdx])
    · exact hc _ (by simp [rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource, rubi07_01_05Rule020LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, List.eraseIdx])) x hf

/-- Drop the independent test on the scale; its needed alternative follows on the source. -/
def rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource : CalculusRule := { rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting with
  id := "integration.rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m:22"
  conditions := rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.conditions.eraseIdx 1 }

noncomputable def rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource.heads : List HeadSemantics := rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.heads

theorem rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource_holds_real : rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource.HoldsForAllExponentsWithHeads rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource.heads .real := by
  obtain ⟨hh, hp⟩ := rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real
  refine ⟨hh, fun E he env hc x hf => ?_⟩
  have hF := hf.self_of_nhds
  have hprop := (hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")))
    (by simp [rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource, rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, List.eraseIdx])).2.2
  simp only [evalWithPowers, Int.cast_ofNat, Int.cast_zero] at hprop
  rw [show (PowerExtension.realWithHeads E).pow (env "c") 2 = env "c" ^ 2 from Real.rpow_two _] at hprop
  simp only [rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource] at hF
  slope_values [rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting] at hF
  rw [show (PowerExtension.realWithHeads E).pow x 2 = x ^ 2 from Real.rpow_two x] at hF
  have hpower : (PowerExtension.realWithHeads E).powDefined (env "d" + env "e" * x ^ 2) (env "p") := by
    exact hF.1.2.2
  have hv : 0 ≤ 1 + (env "c" * x) ^ 2 := by positivity
  have eqv : env "d" + env "e" * x ^ 2 = env "d" * (1 + (env "c" * x) ^ 2) := by rw [hprop]; ring
  rw [eqv] at hpower
  have hscale := integer_power_or_scale_pos_of_defined E hv hpower
  exact hp E he env (fun c hm => by
    simp only [rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hc _ (by simp [rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource, rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, List.eraseIdx])
    · rcases hscale with ⟨k, hk⟩ | hd
      · exact .inl ⟨trivial, k, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 hk⟩
      · exact .inr ⟨trivial, hd⟩
    · exact hc _ (by simp [rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource, rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, List.eraseIdx])
    · exact hc _ (by simp [rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewritingOnRealSource, rubi07_01_05Rule022LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, List.eraseIdx])) x hf

end OSR.Rubi
