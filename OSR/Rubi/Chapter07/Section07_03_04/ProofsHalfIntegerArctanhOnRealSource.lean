module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedLocallyConstantFactor
import OSR.Rubi.Chapter07.Section07_03_04.ProofsLocallyConstantFactor

@[expose] public section

/-! At the printed half-integer order, the real power in the source forces
its quadratic base to be positive. The real inverse hyperbolic tangent chart then
forces the constant scale to be positive, without a separate logarithm test. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_scale_pos_of_half_integer_arctanh (E : HeadInterpretation ℝ)
    {c d e x q : ℝ} (he : c ^ 2 * d + e = 0) (hx : -1 < c * x ∧ c * x < 1)
    (hq : ∃ k : ℤ, q + 1 / 2 = k)
    (hp : (PowerExtension.realWithHeads E).powDefined (d + e * x ^ 2) q) : 0 < d := by
  have hbase : 0 < d + e * x ^ 2 := hp.resolve_right fun ⟨_, k, hk⟩ => by
    obtain ⟨j, hj⟩ := hq
    apply one_half_ne_int (𝕜 := ℝ) (j - k)
    push_cast
    linarith
  have hfactor : 0 < (1 - c*x) * (1 + c*x) := mul_pos (by linarith [hx.2]) (by linarith [hx.1])
  have hf : d + e * x ^ 2 = d * ((1 - c*x) * (1 + c*x)) := by
    linear_combination x^2 * he
  rw [hf] at hbase
  exact pos_of_mul_pos_left hbase hfactor.le

/-- Drop the redundant logarithm test on the half-integer real source. -/
def rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource : CalculusRule := { rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting with
  id := "integration.rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:42"
  conditions := rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.conditions.eraseIdx 2 }

noncomputable def rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource.heads : List HeadSemantics := rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads

theorem rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource_holds_real : rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource.HoldsForAllExponentsWithHeads rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource.heads .real := by
  obtain ⟨hh, hp⟩ := rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_real
  refine ⟨hh, fun E he env hc x hf => ?_⟩
  have hF := hf.self_of_nhds
  have hprop := (hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0))
    (by simp [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource, rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.eraseIdx])).2.2
  simp only [evalWithPowers, Int.cast_ofNat, Int.cast_zero] at hprop
  rw [show (PowerExtension.realWithHeads E).pow (env "c") 2 = env "c" ^ 2 from Real.rpow_two _] at hprop
  have horder := (hc (.int (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))
    (by simp [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource, rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.eraseIdx])).2
  obtain ⟨k, hk⟩ := horder
  have hk := ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).1 hk
  simp only [evalWithPowers, Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_mul] at hk
  rw [show (PowerExtension.realWithHeads E).pow 2 (-1) = (2 : ℝ)⁻¹ from Real.rpow_neg_one _, ← one_div] at hk
  simp only [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource] at hF
  slope_values [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hF
  have ha : -1 < env "c" * x ∧ env "c" * x < 1 := hF.2.1
  have hx2 : (PowerExtension.realWithHeads E).pow x 2 = x ^ 2 := Real.rpow_two x
  rw [hx2] at hF
  have hq : (PowerExtension.realWithHeads E).powDefined (env "d" + env "e" * x ^ 2) (env "q") := hF.1.2
  have hd := real_scale_pos_of_half_integer_arctanh E hprop ha ⟨k, hk⟩ hq
  exact hp E he env (fun c hm => by
    simp only [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact hc _ (by simp [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource, rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.eraseIdx])
    · exact hc _ (by simp [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource, rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.eraseIdx])
    · exact ⟨trivial, hd⟩
    · exact hc _ (by simp [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource, rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.eraseIdx])
    · exact hc _ (by simp [rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource, rubi07_03_04Rule042QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.eraseIdx])) x hf

/-- Drop the redundant logarithm test on the half-integer real source. -/
def rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource : CalculusRule := { rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting with
  id := "integration.rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:108"
  conditions := rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.conditions.eraseIdx 2 }

noncomputable def rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource.heads : List HeadSemantics := rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.heads

theorem rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource_holds_real : rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource.HoldsForAllExponentsWithHeads rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource.heads .real := by
  obtain ⟨hh, hp⟩ := rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_real
  refine ⟨hh, fun E he env hc x hf => ?_⟩
  have hF := hf.self_of_nhds
  have hprop := (hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0))
    (by simp [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource, rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.eraseIdx])).2.2
  simp only [evalWithPowers, Int.cast_ofNat, Int.cast_zero] at hprop
  rw [show (PowerExtension.realWithHeads E).pow (env "c") 2 = env "c" ^ 2 from Real.rpow_two _] at hprop
  have horder := (hc (.int (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))
    (by simp [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource, rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.eraseIdx])).2
  obtain ⟨k, hk⟩ := horder
  have hk := ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).1 hk
  simp only [evalWithPowers, Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_mul] at hk
  rw [show (PowerExtension.realWithHeads E).pow 2 (-1) = (2 : ℝ)⁻¹ from Real.rpow_neg_one _, ← one_div] at hk
  simp only [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource] at hF
  slope_values [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting] at hF
  have ha : -1 < env "c" * x ∧ env "c" * x < 1 := hF.2.1
  have hx2 : (PowerExtension.realWithHeads E).pow x 2 = x ^ 2 := Real.rpow_two x
  rw [hx2] at hF
  have hq : (PowerExtension.realWithHeads E).powDefined (env "d" + env "e" * x ^ 2) (env "q") := hF.1.2.2
  have hd := real_scale_pos_of_half_integer_arctanh E hprop ha ⟨k, hk⟩ hq
  exact hp E he env (fun c hm => by
    simp only [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact hc _ (by simp [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource, rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.eraseIdx])
    · exact hc _ (by simp [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource, rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.eraseIdx])
    · exact ⟨trivial, hd⟩
    · exact hc _ (by simp [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource, rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.eraseIdx])
    · exact hc _ (by simp [rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewritingOnHalfIntegerRealSource, rubi07_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, List.eraseIdx])) x hf

end OSR.Rubi
