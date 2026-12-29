module

public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules001To014OfLinearPower
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRule004LinearPowerTimesSinhOverLinearInCoshReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Hyperbolic exponential reduction at an arbitrary affine order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The order is unrestricted except for the written coefficient divisor. -/
def rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionAtAnyOrder : CalculusRule := {
  rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate with
  id := "integration.rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionAtAnyOrder"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:4"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)] }

private theorem hyperbolic_fraction {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {a b E : 𝕜} (hb : b ≠ 0) (hE : E ≠ 0) (hab : a ^ 2 - b ^ 2 = 0)
    (hC : a + b * ((E + E⁻¹) / 2) ≠ 0) :
    a + b * E ≠ 0 ∧
      ((E - E⁻¹) / 2) * (a + b * ((E + E⁻¹) / 2))⁻¹ = -(b⁻¹) + 2 * E * (a + b * E)⁻¹ := by
  have hA : a + b * E ≠ 0 := by
    intro h
    have ha : a = -(b * E) := eq_neg_of_add_eq_zero_left h
    rw [ha] at hab
    have hE2 : E ^ 2 = 1 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (_ : b ^ 2 * (E ^ 2 - 1) = 0)).resolve_left (pow_ne_zero 2 hb)
      linear_combination hab
    have hi : E⁻¹ = E := by
      calc
        E⁻¹ = E⁻¹ * (E * E) := by rw [← pow_two, hE2, mul_one]
        _ = E := by rw [← mul_assoc, inv_mul_cancel₀ hE, one_mul]
    apply hC
    rw [hi]
    linear_combination h
  refine ⟨hA, ?_⟩
  let D := a + b * ((E + E⁻¹) / 2)
  have hD : D * (2 * E) = 2*a*E + b*(E^2+1) := by dsimp [D]; field_simp
  change ((E - E⁻¹) / 2) * D⁻¹ = _
  have hmain : (E ^ 2 - 1) * (b * (a + b * E)) = (b * E - a) * (D * (2 * E)) := by
    rw [hD]
    linear_combination 2 * E * hab
  have hs : (E - E⁻¹) / 2 = (E ^ 2 - 1) / (2 * E) := by field_simp
  rw [hs, ← div_eq_mul_inv, div_div]
  have hr : -b⁻¹ + 2 * E * (a + b * E)⁻¹ = (b * E - a) / (b * (a + b * E)) := by
    field_simp [hA, hb]
    ring
  rw [hr, div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hE) hC) (mul_ne_zero hb hA)]
  simpa [mul_comm D] using hmain

private theorem affine_power_sinh_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (hnz : ∀ z, I.exp z ≠ 0)
    (hc : ∀ z, I.fn .cosh z = (I.exp z + (I.exp z)⁻¹) / 2)
    (hs : ∀ z, I.fn .sinh z = (I.exp z - (I.exp z)⁻¹) / 2) :
    ReductionHoldsForAllExponents I P "x"
      rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionAtAnyOrder.conditions
      rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionAtAnyOrder.body
      rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionAtAnyOrder.result
      rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionAtAnyOrder.integrals := by
  intro env cond t hF
  simp [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionAtAnyOrder,
    rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at cond hF ⊢
  simp only [K.pow_neg_one, K.pow_two, neg_one_mul, ← sub_eq_add_neg] at *
  obtain ⟨hab, ⟨hb, hf⟩, hm⟩ := cond
  have near := (hF.1.1.and hF.2.2).mono fun w ⟨hW, hC⟩ => by
    have hC := K.ne_zero_of_ne_zero_or_powDefined_neg_one hC
    rw [hc] at hC
    have h := hyperbolic_fraction hb (hnz (env "c" + env "d" * w)) hab hC
    exact And.intro h (And.intro hW (K.defined_add_one hW))
  refine ⟨⟨hF.1.1, near.mono fun _ h => Or.inl h.1.1⟩, fun Φ hΦ =>
    ⟨⟨near.mono fun _ h => h.2.2, Or.inl ⟨⟨hb, hf⟩, hm⟩⟩, ?_⟩⟩
  obtain ⟨⟨hE, hfrac⟩, hW, hW1⟩ := near.self_of_nhds
  have hd := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have hP := K.hasDerivAt_comp_div (f := fun w => env "e" + env "f" * w) hW1 hd
  refine ((hP.mul_const _).neg.add (hΦ.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ (K.ne_zero _ _ hW), hs, hc]
  conv_rhs => rw [mul_assoc, hfrac]
  field_simp [K.ne_zero _ _ hW, hb, hf, hm, hE]

theorem rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionAtAnyOrder_holds_real :
    rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionAtAnyOrder.HoldsForAllExponents .real :=
  affine_power_sinh_reduction PowerDerivativeLaws.real Real.exp_ne_zero
    Section06_07_09.real_cosh_eq_exp_add_inv Section06_07_09.real_sinh_eq_exp_sub_inv

theorem rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionAtAnyOrder_holds_complex :
    rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionAtAnyOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| affine_power_sinh_reduction PowerDerivativeLaws.complex Complex.exp_ne_zero
    Section06_07_09.complex_cosh_eq_exp_add_inv Section06_07_09.complex_sinh_eq_exp_sub_inv

noncomputable def affineSinhReductionSample (s : String) : ℝ :=
  if s = "m" then 1 / 2 else if s = "c" ∨ s = "d" then 0 else 1

/-- The stationary phase is permitted, with a nonintegral affine order. -/
theorem rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionAtAnyOrder_instance :
    let r := rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionAtAnyOrder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real affineSinhReductionSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update affineSinhReductionSample "x" 0) r.body := by
  norm_num [rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionAtAnyOrder,
    rubi06_07_09Rule004LinearPowerTimesSinhOverLinearInCoshReductionNondegenerate, affineSinhReductionSample,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    Function.update, Real.cosh_zero]

end OSR.Rubi
