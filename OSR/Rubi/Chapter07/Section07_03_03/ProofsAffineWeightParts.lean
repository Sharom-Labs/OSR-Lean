module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03.StatedRules001To022
import OSR.FractionalPower.Functions
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Lowering the inverse hyperbolic power against an affine weight -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem affine_weight_parts (K : PowerDerivativeLaws I P)
    {U Φ : 𝕜 → 𝕜} {d e t q p k D : 𝕜} (hE : e * (q + 1) ≠ 0) (hD : D ≠ 0)
    (hL : P.powDefined (d + e * t) q) (hU : P.powDefined (U t) p)
    (hU' : HasDerivAt U (k / D) t)
    (hΦ : HasDerivAt Φ (P.pow (U t) (p + -1) * (P.pow (d + e * t) (q + 1) * D⁻¹)) t) :
    HasDerivAt (fun x => P.pow (d + e * x) (q + 1) * P.pow (U x) p * (e * (q + 1))⁻¹ +
      -(k * p * (e * (q + 1))⁻¹ * Φ x)) (P.pow (d + e * t) q * P.pow (U t) p) t := by
  have hL' := K.hasDerivAt_comp_div (f := fun x => d + e * x)
    (K.defined_of_eq_add_int 1 hL (show q + 1 = q + ↑(1 : ℤ) by push_cast; ring))
    (((hasDerivAt_id' t).const_mul e).const_add d)
  have hV := K.hasDerivAt_comp_div hU hU'
  refine (((hL'.fun_mul hV).mul_const _).fun_add ((hΦ.const_mul _).fun_neg)).congr_deriv ?_
  have hL0 := K.ne_zero _ _ hL
  have hU0 := K.ne_zero _ _ hU
  rw [K.pow_eq_pow_mul_of_eq_add_nat hL0 (q + 1) q 1 (by push_cast; ring),
    K.pow_eq_pow_mul_of_eq_add_nat hU0 p (p + -1) 1 (by push_cast; ring)]
  simp only [pow_one]
  have he := left_ne_zero_of_mul hE
  have hq := right_ne_zero_of_mul hE
  field_simp
  ring

/-- Lower the inverse hyperbolic power with only the affine primitive's nonzero divisor. -/
def rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReductionWithNonzeroAffineDivisor : CalculusRule :=
  { rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction with
    id := "integration.rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReductionWithNonzeroAffineDivisor"
    description := "Lower the inverse hyperbolic power using the affine primitive"
    conditions := [.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)] }

private theorem rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReductionWithNonzeroAffineDivisor_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReductionWithNonzeroAffineDivisor.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReductionWithNonzeroAffineDivisor, rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one, neg_one_mul] at *
  obtain ⟨hL, ⟨hA, hU⟩⟩ := hF
  obtain ⟨hE, hq⟩ := hcs
  let D (x : 𝕜) := 1 + -(c * x) ^ 2
  have hD := hA.mono fun x h => by simpa only [D, sub_eq_add_neg] using ic.arctanh_ne _ h
  have hU' : HasDerivAt (fun x => a + b * I.fn .arctanh (c * x)) (b * c / D t) t := by
    have h := (((hasDerivAt_fun_comp (f := fun x => c * x) (ic.hasDerivAt_arctanh _ hA.self_of_nhds)
      ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a)
    simpa only [D, one_mul, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have hDen (x : 𝕜) : 1 + -(c ^ 2 * x ^ 2) = D x := by dsimp [D]; ring
  simp only [neg_mul, hDen]
  have hL' := hL.mono fun x h => K.defined_of_eq_add_int 1 h (show q + 1 = q + ↑(1 : ℤ) by push_cast; ring)
  have hU'' := hU.mono fun x h => K.defined_of_eq_add_int (-1) h (show p + -1 = p + ↑(-1 : ℤ) by push_cast; ring)
  have hD' := hD.mono fun x h => (Or.inl h : D x ≠ 0 ∨ P.powDefined (D x) (-1))
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  simpa only [neg_mul, mul_neg] using affine_weight_parts K (mul_ne_zero hE hq) hD.self_of_nhds
    hL.self_of_nhds hU.self_of_nhds hU' hΦ

theorem rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReductionWithNonzeroAffineDivisor_holds_real : rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReductionWithNonzeroAffineDivisor.HoldsForAllExponents .real :=
  rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReductionWithNonzeroAffineDivisor_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReductionWithNonzeroAffineDivisor_holds_complex : rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReductionWithNonzeroAffineDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_03Rule011LinearPowerTimesPowerOfLinearInArctanhReductionWithNonzeroAffineDivisor_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- Lower the inverse hyperbolic power with only the affine primitive's nonzero divisor. -/
def rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReductionWithNonzeroAffineDivisor : CalculusRule :=
  { rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction with
    id := "integration.rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReductionWithNonzeroAffineDivisor"
    description := "Lower the inverse hyperbolic power using the affine primitive"
    conditions := [.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)] }

private theorem rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReductionWithNonzeroAffineDivisor_holds_of_laws (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReductionWithNonzeroAffineDivisor.HoldsAwayFromExcludedPointsWithPowers I P := by
  intro env hcs t hF
  simp [rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReductionWithNonzeroAffineDivisor, rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one, neg_one_mul] at *
  obtain ⟨hL, ⟨⟨hArg, hA⟩, hU⟩⟩ := hF
  obtain ⟨hE, hq⟩ := hcs
  let D (x : 𝕜) := 1 + -(c * x) ^ 2
  have hct (x : 𝕜) (hx : (¬c = 0 ∧ ¬x = 0) ∨ P.powDefined (c * x) (-1)) : c * x ≠ 0 :=
    K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa only [mul_eq_zero, not_or] using hx)
  have product (x : 𝕜) (hx : c * x ≠ 0) :
      (1 + -((c * x)⁻¹) ^ 2) * (c * x) ^ 2 = -D x := by
    let y := c * x
    change (1 + -(y⁻¹) ^ 2) * y ^ 2 = -(1 + -y ^ 2)
    have hy : y ≠ 0 := hx
    field_simp
    ring
  have hD := (hA.and hArg).mono fun x ⟨h, hx⟩ => by
    have h0 : 1 + -((c * x)⁻¹) ^ 2 ≠ 0 := by
      simpa only [sub_eq_add_neg] using ic.arctanh_ne _ h
    exact neg_ne_zero.mp (product x (hct x hx) ▸ mul_ne_zero h0 (pow_ne_zero _ (hct x hx)))
  have ht := hct t hArg.self_of_nhds
  have hU' : HasDerivAt (fun x => a + b * I.fn .arctanh (c * x)⁻¹) (b * c / D t) t := by
    refine (((hasDerivAt_fun_comp (f := fun x => (c * x)⁻¹) (ic.hasDerivAt_arctanh _ hA.self_of_nhds)
      (((hasDerivAt_id' t).const_mul c).fun_inv ht)).const_mul b).const_add a).congr_deriv ?_
    rw [show 1 + -((c * t)⁻¹) ^ 2 = -D t / (c * t) ^ 2 from
      (eq_div_iff (pow_ne_zero _ ht)).mpr (product t ht)]
    have h0 := hD.self_of_nhds
    have hc := left_ne_zero_of_mul ht
    have hx := right_ne_zero_of_mul ht
    field_simp
  have hDen (x : 𝕜) : 1 + -(c ^ 2 * x ^ 2) = D x := by dsimp [D]; ring
  simp only [neg_mul, hDen]
  have hL' := hL.mono fun x h => K.defined_of_eq_add_int 1 h (show q + 1 = q + ↑(1 : ℤ) by push_cast; ring)
  have hU'' := hU.mono fun x h => K.defined_of_eq_add_int (-1) h (show p + -1 = p + ↑(-1 : ℤ) by push_cast; ring)
  have hD' := hD.mono fun x h => (Or.inl h : D x ≠ 0 ∨ P.powDefined (D x) (-1))
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  simpa only [neg_mul, mul_neg] using affine_weight_parts K (mul_ne_zero hE hq) hD.self_of_nhds
    hL.self_of_nhds hU.self_of_nhds hU' hΦ

theorem rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReductionWithNonzeroAffineDivisor_holds_real : rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReductionWithNonzeroAffineDivisor.HoldsForAllExponents .real :=
  rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReductionWithNonzeroAffineDivisor_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReductionWithNonzeroAffineDivisor_holds_complex : rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReductionWithNonzeroAffineDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_03Rule012LinearPowerTimesPowerOfLinearInArccothReductionWithNonzeroAffineDivisor_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
