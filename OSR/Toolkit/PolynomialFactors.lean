module

public import OSR.Heads.Polynomial
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section

/-!
# Powers of the factors of a polynomial

Where a polynomial varies, a polynomial of degree 4 with its coefficients, and `u^p = u^(p - k) v^(k - p) v^p` for
products `u = v w`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Polynomial Filter Topology

/-- A polynomial that is not constant varies near every point. -/
theorem hasNonzeroDerivativeNear_polynomial {p : Polynomial ℂ} (hp : p.natDegree ≠ 0) (t : ℂ) : HasNonzeroDerivativeNear t fun v => p.eval v := by
  have h0 : p.derivative ≠ 0 := fun h => hp (derivative_eq_zero.1 h)
  have hf : {v | p.derivative.IsRoot v}.Finite := finite_setOfPred_isRoot h0
  refine ⟨fun v => p.derivative.eval v, ?_⟩
  have h1 : ∀ᶠ v in 𝓝[≠] t, v ∉ {v | p.derivative.IsRoot v} \ {t} :=
    nhdsWithin_le_nhds (hf.sdiff.isClosed.compl_mem_nhds (by simp))
  filter_upwards [h1, self_mem_nhdsWithin] with v h2 h3
  exact ⟨p.hasDerivAt v, fun h => h2 ⟨h, h3⟩⟩

/-- A polynomial function whose degree is not 0 varies near every point. -/
theorem IsPolynomialFunction.hasNonzeroDerivativeNear {E : HeadInterpretation ℂ} (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) {f : PartialFunction ℂ} (hf : IsPolynomialFunction f)
    (h : E.bind polynomialDegree.sym [f.val] [] ≠ 0) (t : ℂ) : HasNonzeroDerivativeNear t f.val := by
  have e : f.val = fun v => (polynomialOfFunction f.val).eval v := funext fun v => (polynomialOfFunction_eval hf v).symm
  rw [e]
  exact hasNonzeroDerivativeNear_polynomial (fun h0 => h (by rw [exponent_head_eq_natDegree hX, h0, Nat.cast_zero])) t

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A polynomial function has a derivative at every point. -/
theorem IsPolynomialFunction.differentiableAt [CharZero 𝕜] {f : PartialFunction 𝕜} (hf : IsPolynomialFunction f) (t : 𝕜) : DifferentiableAt 𝕜 f.val t := by
  have e : f.val = fun v => (polynomialOfFunction f.val).eval v := funext fun v => (polynomialOfFunction_eval hf v).symm
  rw [e]
  exact ((polynomialOfFunction f.val).hasDerivAt t).differentiableAt

/-- A power of a product, from the powers with the exponent `e = p - k`. -/
theorem InterpretationLaws.power_from_factors (L : InterpretationLaws I P) {u v w p e : 𝕜} {k : ℤ} (he : e = p + -1 * k) (h : u = v * w)
    (hu : P.powDefined u p) (hv : P.powDefined v p) (hw : P.powDefined w p) :
    P.pow u e * (P.pow v e * P.pow w e)⁻¹ * (P.pow v p * P.pow w p) = P.pow u p := by
  obtain ⟨-, u1⟩ := L.pow_exponent_split he hu
  obtain ⟨v0, v1⟩ := L.pow_exponent_split he hv
  obtain ⟨w0, w1⟩ := L.pow_exponent_split he hw
  have v2 := L.alg.ne_zero _ _ v0
  have w2 := L.alg.ne_zero _ _ w0
  rw [u1, v1, w1, h, mul_zpow]
  field_simp

/-- As `InterpretationLaws.power_from_factors`, for `u = v^r w`. -/
theorem InterpretationLaws.power_from_power (L : InterpretationLaws I P) {u v w p e r : 𝕜} {k : ℤ} (he : e = p + -1 * k) (h : u = P.pow v r * w)
    (hu : P.powDefined u p) (hr : P.powDefined v r) (hv : P.powDefined v (r * e)) (hw : P.powDefined w p) :
    P.pow u e * (P.pow v (r * e) * P.pow w e)⁻¹ * (P.pow v (p * r) * P.pow w p) = P.pow u p := by
  obtain ⟨-, u1⟩ := L.pow_exponent_split he hu
  obtain ⟨w0, w1⟩ := L.pow_exponent_split he hw
  have v1 := (L.pow_mul_split he hr hv).2
  have v2 := L.alg.ne_zero _ _ hv
  have w2 := L.alg.ne_zero _ _ w0
  rw [u1, mul_comm p r, v1, w1, h, mul_zpow]
  field_simp

/-- A polynomial of degree 4, with its coefficients. -/
theorem coefficients_four [CharZero 𝕜] (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning) (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    {f : PartialFunction 𝕜} (hf : IsPolynomialFunction f) (h : I.ext.bind polynomialDegree.sym [f.val] [] = 4) :
    ∃ k0 k1 k2 k3 k4 : 𝕜,
      (I.ext.bindDefined polynomialCoefficient.sym [f] [0] ∧ I.ext.bind polynomialCoefficient.sym [f.val] [0] = k0) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [f] [1] ∧ I.ext.bind polynomialCoefficient.sym [f.val] [1] = k1) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [f] [2] ∧ I.ext.bind polynomialCoefficient.sym [f.val] [2] = k2) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [f] [3] ∧ I.ext.bind polynomialCoefficient.sym [f.val] [3] = k3) ∧
      (I.ext.bindDefined polynomialCoefficient.sym [f] [4] ∧ I.ext.bind polynomialCoefficient.sym [f.val] [4] = k4) ∧
      ∀ t, f.val t = k0 + k1 * t + k2 * t ^ 2 + k3 * t ^ 3 + k4 * t ^ 4 := by
  have c0 := coefficient_head_eq_polynomial_coeff hC hf 0 Nat.cast_zero.symm
  have c1 := coefficient_head_eq_polynomial_coeff hC hf 1 Nat.cast_one.symm
  have c2 := coefficient_head_eq_polynomial_coeff hC hf 2 (Nat.cast_ofNat (n := 2)).symm
  have c3 := coefficient_head_eq_polynomial_coeff hC hf 3 (Nat.cast_ofNat (n := 3)).symm
  have c4 := coefficient_head_eq_polynomial_coeff hC hf 4 (Nat.cast_ofNat (n := 4)).symm
  have hn : (polynomialOfFunction f.val).natDegree < 5 := by
    rw [natDegree_eq_of_exponent_head_eq hX 4 (h.trans (Nat.cast_ofNat (n := 4)).symm)]
    norm_num
  refine ⟨_, _, _, _, _, c0, c1, c2, c3, c4, fun t => ?_⟩
  rw [eval_coefficients hf hn]
  simp [Finset.sum_range_succ]

end OSR.Toolkit
