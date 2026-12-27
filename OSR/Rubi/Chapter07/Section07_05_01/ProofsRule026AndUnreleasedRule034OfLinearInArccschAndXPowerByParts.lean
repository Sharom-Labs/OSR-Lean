module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules025To026AndUnreleasedRules033To034
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter07.Section07_05_01.ProofsRule016QuadraticBinomialPowerTimesLinearInArccschByParts
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.EllipticRoot

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1, release rule 26 and list rule 34: a real form

As for release rule 16 (`rubi07_05_01Rule016QuadraticBinomialPowerTimesLinearInArccschByPartsRealForm`): neither root of the printed result is ever real, and with
the opposite signs under both roots their product changes its sign. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- 7.5.1 #26 of the release with real roots:
`(a + b arccsch (c x)) u + b c x/√(c² x²) ∫ u/(x √(1 + c² x²))` with `u = ∫ (f x)^m (d + e x²)^p`. -/
def rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm : CalculusRule := {rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts with
  id := rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.id ++ "RealForm"
  result := .app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1"))
    (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x"))
      (.pow (.app2 .root (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))
        (.int 2)) (.int (-1)))) (.var "I2"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add
      (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.int 1)
      (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)))
        (.int (-1)))))]}

def rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.heads : List HeadSemantics := []

/-- 7.5.1 #34 of the list, which has the same integrand as #26 of the release. -/
def rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm : CalculusRule := {rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts with
  id := rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.id ++ "RealForm"
  result := rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.result
  integrals := rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.integrals}

def rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.heads : List HeadSemantics := []

theorem Section07_05_01.arccsch_by_parts_real (E : HeadInterpretation ℝ) :
    SharedIntegralReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" [] rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts.body
      rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.result rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.integrals := by
  intro env _ t hF Φ hΦ
  have K := PowerDerivativeLaws.realWithHeads E
  have h1 := hΦ _ (List.mem_cons_self ..)
  have h2 := hΦ _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  clear hΦ
  simp [rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm, rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByParts, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real, assignmentWithIntegralValues] at hF h1 h2 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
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
  have dA := ((hasDerivAt_arsinh_inv hc ht).const_mul b).const_add a
  have dK := h2.const_mul (b * c * (t * (√(c ^ 2 * t ^ 2))⁻¹))
  refine (((dA.fun_mul h1).fun_add dK).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_div_sqrt_mul_sq_eq (d := c ^ 2) (by positivity) ht] with v hv
    rw [← hv, mul_inv, mul_comm c⁻¹]
    ring
  · rw [mul_inv t, mul_inv c, mul_comm c⁻¹]
    ring

theorem rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.heads rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule026XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.heads], fun E _ => Section07_05_01.arccsch_by_parts_real E⟩

theorem rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.heads rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01UnreleasedRule034XPowerTimesQuadraticBinomialPowerTimesLinearInArccschByPartsRealForm.heads], fun E _ => Section07_05_01.arccsch_by_parts_real E⟩

end OSR.Rubi
