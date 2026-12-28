module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRule024AndUnreleasedRule019
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Real

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.1: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x + c x^2)^p dx` on the real interval between the roots,
with its decreasing affine limit: with `q^2 = b^2 - 4 a c`, `1 - z` is
`(q - b - 2 c x)/(2 q)`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- Noninteger orders use the quadratic's positive interval, including its decreasing affine limit. -/
def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder : CalculusRule := { rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate with
  id := "integration.rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:19"
  conditions := [.nint (.var "p"),
    .ge (.int 0) (.var "c"),
    .or (.gt (.int 0) (.var "c")) (.gt (.int 0) (.var "b"))] }

noncomputable def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder.heads : List HeadSemantics := rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate.heads

/-- Noninteger orders use the quadratic's positive interval, including its decreasing affine limit. -/
def rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateAtNonintegerOrder : CalculusRule := { rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerate with
  id := "integration.rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateAtNonintegerOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:24"
  conditions := [.nint (.var "p"),
    .ge (.int 0) (.var "c"),
    .or (.gt (.int 0) (.var "c")) (.gt (.int 0) (.var "b"))] }

noncomputable def rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateAtNonintegerOrder.heads : List HeadSemantics := rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerate.heads

theorem rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder.heads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder.heads, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate.heads, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd,
      K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_two_real, intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hp, hcle, hbneg⟩ := hcs
  have hs : c < 0 ∨ (c = 0 ∧ b < 0) := by
    rcases hcle with h | h
    · exact .inl h
    · exact .inr ⟨h.symm, hbneg.resolve_left (by linarith)⟩
  have hn1 : p + 1 ≠ 0 := fun h => hp (-1) (by push_cast; linarith)
  have hb : ¬IsNonpositiveInteger (p + 1) := not_isNonpositiveInteger_of_not_int fun k h => hp (k - 1) (by push_cast; linarith)
  have hC : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (a + b * v + c * v ^ 2) p).mono fun v h => pos_of_pow_defined h
        hp
  have hab : 4 * a * c < b ^ 2 := by
    have h := hC.self_of_nhds
    rcases hs with hc | ⟨rfl, hb⟩
    · nlinarith [mul_neg_of_pos_of_neg h hc, sq_nonneg (b + 2 * c * t)]
    · nlinarith [mul_pos_of_neg_of_neg hb hb]
  have hab' := hab.le
  have hq0 : 0 < √(b ^ 2 + -(4 * a * c)) := Real.sqrt_pos.2 (by linarith)
  have hq : √(b ^ 2 + -(4 * a * c)) ^ 2 = b ^ 2 + -(4 * a * c) := Real.sq_sqrt (by linarith)
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  have hprod : ∀ v : ℝ,
      (q + -b + -(2 * c * v)) * (b + q + 2 * c * v) = -(4 * c) * (a + b * v + c * v ^ 2) :=
    fun v => by linear_combination hq
  have h : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 ∧
      0 < q + -b + -(2 * c * v) ∧
      0 < (q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹) ∧
      (b + q + 2 * c * v) * (q⁻¹ * 2⁻¹) = 1 - (q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹) := by
    filter_upwards [hC] with v h1
    have hL : 0 < q + -b + -(2 * c * v) := by
      rcases hs with hc | ⟨rfl, hb⟩
      · have h2 := mul_pos (by linarith : 0 < -(4 * c)) h1
        rw [← hprod] at h2
        by_contra h
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by linarith))) h2
      · linarith
    refine ⟨h1, hL, by positivity, ?_⟩
    field_simp
    ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (-p) (p + 1) (p + 2) ((b + q + 2 * c * v)
      * (q⁻¹ * 2⁻¹))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.1
    have hv2 := hv.2.2.2
    exact hypergeometric2F1Domain_of_lt_one hb (by ring) (by rw [hv2]; linarith)
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.1
  have hzt := ht.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => (q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹)) (-(2 * c) * (q⁻¹ * 2⁻¹)) t
      := by
    exact (((hasDerivAt_id' t).const_mul (2 * c)).fun_neg.const_add (q + -b)).mul_const _
        |>.congr_deriv (by ring)
  have dY : HasDerivAt (fun v => (a + b * v + c * v ^ 2) ^ (p + 1) * (2 * q * (q + -b + -(2 * c *
      v))⁻¹)) ((p + 1) * (-q * (a + b * t + c * t ^ 2) ^ p) + p * ((-(2 * c) * (q⁻¹ * 2⁻¹)) / ((q +
      -b + -(2 * c * t)) * (q⁻¹ * 2⁻¹))) * ((a + b * t + c * t ^ 2) ^ (p + 1) * (2 * q * (q + -b +
      -(2 * c * t))⁻¹))) t := by
    refine ((hasDerivAt_rpow (p + 1) hasDerivAt_quadratic_real (by assumption)).fun_mul
      ((((((hasDerivAt_id' t).const_mul (2 * c)).fun_neg.const_add (q + -b))).fun_inv (ne_of_gt (by
          assumption))).const_mul (2 * q))).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t + c * t ^ 2))]
    generalize (a + b * t + c * t ^ 2) ^ p = Y
    generalize eL : q + -b + -(2 * c * t) = L at *
    generalize eM : b + q + 2 * c * t = M at *
    field_simp
    subst eL eM
    linear_combination (p + 1) * Y * hprod t
  have main := hasDerivAt_mul_base_power_mul_hypergeometric2F1 (p := p) (c := p + 2) (z := fun v => (b + q + 2 * c * v) * (q⁻¹ * 2⁻¹))
      hb (by ring)
    (h.mono fun v hv => hv.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t + c * t ^ 2))]
      generalize (a + b * t + c * t ^ 2) ^ p = Y
      generalize eL : q + -b + -(2 * c * t) = L at *
      generalize eM : b + q + 2 * c * t = M at *
      field_simp
      subst eL eM
      linear_combination Y * hq)
  refine ((main.const_mul (-((p + 1)⁻¹ * q⁻¹))).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.1
    dsimp only
    rw [Real.rpow_add_one hv1.ne']
    have hv2 := hv.2.1
    generalize ((q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹)) ^ p = X
    generalize realHypergeometric2F1 _ _ _ _ = Z
    field_simp
  · field_simp

/-- The release formula is the same primitive on this real domain. -/
theorem rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateAtNonintegerOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateAtNonintegerOrder.heads rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateAtNonintegerOrder .real :=
  rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder_holds_real

end
end OSR.Rubi
