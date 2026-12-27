module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules015To034AndUnreleasedRules031To036
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1, rule 16: a real form

The printed result has `1/√(-c² x²)` before the integral of `u/(x √(-1 - c² x²))`; neither root is
ever real.  With the opposite signs under both roots their product changes its sign. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- 7.5.1 #16 with real roots:
`(a + b arccsch (c x)) u + b c x/√(c² x²) ∫ u/(x √(1 + c² x²))` with `u = ∫ (d + e x²)^p`. -/
def rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm : CalculusRule := {rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts with
  id := rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts.id ++ "RealForm"
  offCutComplex := []
  conditions := []
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1"))
    (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))
      (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))
        (.int 2)) (.int (-1)))) (.var "I2"))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e")
      (.pow (.var "x") (.int 2)))) (.var "p"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1)
      (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)))
        (.int (-1)))))]}

def rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.heads : List HeadSemantics := []

theorem Section07_05_01.hasDerivAt_arsinh_inv {c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (fun v => Real.arsinh (c * v)⁻¹)
      (-(c * t * (√(c ^ 2 * t ^ 2))⁻¹) * (t * √(1 + c ^ 2 * t ^ 2))⁻¹) t := by
  have h1 : c * t ≠ 0 := mul_ne_zero hc ht
  have h2 : 0 < (c * t) ^ 2 := by positivity
  have h3 : 0 < 1 + (c * t) ^ 2 := by positivity
  have dl : HasDerivAt (fun v => c * v) c t := by simpa using (hasDerivAt_id t).const_mul c
  refine ((dl.fun_inv h1).arsinh).congr_deriv ?_
  have e1 : 1 + ((c * t)⁻¹) ^ 2 = (1 + (c * t) ^ 2) / (c * t) ^ 2 := by
    field_simp
    ring
  have s1 := Real.sqrt_pos.2 h2
  have s2 := Real.sqrt_pos.2 h3
  have q1 := Real.sq_sqrt h2.le
  rw [smul_eq_mul, e1, Real.sqrt_div h3.le, ← mul_pow]
  generalize √(1 + (c * t) ^ 2) = r at *
  generalize √((c * t) ^ 2) = s at *
  field_simp
  rw [q1]
  ring

theorem rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.heads rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.heads], fun E _ => ?_⟩
  change SharedIntegralReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" [] rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts.body
    rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.result rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.integrals
  intro env _ t hF Φ hΦ
  have K := PowerDerivativeLaws.realWithHeads E
  have h1 := hΦ _ (List.mem_cons_self ..)
  have h2 := hΦ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  clear hΦ
  simp [rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm, rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByParts, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, assignmentWithIntegralValues] at hF h1 h2 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  obtain ⟨hF1, hF2⟩ := hF
  have near : ∀ᶠ v in 𝓝 t, c ≠ 0 ∧ v ≠ 0 := hF2.mono fun v hv =>
    mul_ne_zero_iff.1 (ne_zero_of_or_pow_neg_one_defined_real hv fun h => mul_ne_zero h.1 h.2)
  obtain ⟨hc, ht⟩ := near.self_of_nhds
  have p1 : ∀ v : ℝ, 0 < 1 + c ^ 2 * v ^ 2 := fun v => by positivity
  have p2 : ∀ v : ℝ, v ≠ 0 → 0 < c ^ 2 * v ^ 2 := fun v hv => by positivity
  refine ⟨⟨hF1, .of_forall fun v => (p1 v).le,
    near.mono fun v hv => .inl ⟨hv.2, (Real.sqrt_pos.2 (p1 v)).ne'⟩⟩,
    ⟨hF2, .of_forall fun v => by positivity,
      near.mono fun v hv => .inl (Real.sqrt_pos.2 (p2 v hv.2)).ne'⟩, ?_⟩
  have dA := ((Section07_05_01.hasDerivAt_arsinh_inv hc ht).const_mul b).const_add a
  have dK := h2.const_mul (b * c * (t * (√(c ^ 2 * t ^ 2))⁻¹))
  refine (((dA.fun_mul h1).fun_add dK).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_div_sqrt_mul_sq_eq (d := c ^ 2) (by positivity) ht] with v hv
    rw [← hv, mul_inv, mul_comm c⁻¹]
    ring
  · rw [mul_inv t, mul_inv c, mul_comm c⁻¹]
    ring

end OSR.Rubi
