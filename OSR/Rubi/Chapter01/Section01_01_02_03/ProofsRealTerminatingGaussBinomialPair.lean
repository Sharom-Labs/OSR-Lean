module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules014To015
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.TerminatingBinomialGauss

@[expose] public section
noncomputable section

/-! # The written real Gauss primitive when the series terminates

The original formula stays fixed. If the second top parameter is a
nonpositive integer, the Gauss function is defined even when its real
argument is greater than one. The written normalization ratio itself
can then be negative: its printed power has an integral exponent.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

/-- A positive integral `p` removes the Gauss cut without changing the written prefactor. -/
def rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries : CalculusRule := { rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm with
  id := "integration.rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries"
  legacyId := rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.legacyId
  conditions := rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.conditions ++ [.int (.var "p"), .gt (.var "p") (.int 0)] }

def rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries.heads : List HeadSemantics := rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.heads

theorem rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries_holds_real :
    rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries.heads .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  let K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries.heads, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.heads]) hE
  have hcs' : ∀ c ∈ rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c :=
    fun c h => hcs c (List.mem_append_left _ h)
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "p")) (List.mem_append_right _ (by simp))
  have hp : env "p" = k := (intValue?_eq_some_iff _ _).1 hk
  have hkpos : 0 < k := by
    have hh := hcs (.gt (.var "p") (.int 0)) (List.mem_append_right _ (by simp))
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, hp] using hh
  have ha := ne_zero_of_conditionHoldsWithPowers hcs' "a" (by simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm])
  have hc := ne_zero_of_conditionHoldsWithPowers hcs' "c" (by simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm])
  have hq := hcs' _ (show rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.conditions[1] ∈ _ from List.mem_cons_of_mem _ List.mem_cons_self)
  simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hp] at hq
  have hb : ¬IsNonpositiveInteger (2⁻¹ : ℝ) := Hypergeometric2F1DerivativeLaws.half_not_isNonpositiveInteger (by norm_num)
  generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d, eq : env "q" = q at *
  let A := fun v : ℝ => a + b * v ^ (2 : ℕ)
  let C := fun v : ℝ => c + d * v ^ (2 : ℕ)
  let B := fun v => c * A v / (a * C v)
  let z := fun v => -(b * c - a * d) * v ^ (2 : ℕ) / (a * C v)
  have near : ∀ᶠ v in 𝓝 t,
      (PowerExtension.realWithHeads E).powDefined (A v) k ∧
      (PowerExtension.realWithHeads E).powDefined (C v) q := by
    filter_upwards [hF] with v hv
    simpa [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, DefinedWithPowers, evalWithPowers, K.pow_two, ea, eb, ec, ed, hp, eq] using hv
  have hq' : q + 1 = -((2 : ℝ)⁻¹ + k) := by
    apply (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0))
    rw [mul_add, mul_neg, mul_add, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)]
    linear_combination hq
  have heZ (v : ℝ) : (a * d + -(b * c)) * v ^ (2 : ℕ) * ((c + d * v ^ (2 : ℕ))⁻¹ * a⁻¹) = z v := by
    simp only [z, C, div_eq_mul_inv, mul_inv_rev]; ring
  have h3 : (3 : ℝ) * 2⁻¹ = 2⁻¹ + 1 := by norm_num
  have heB (v : ℝ) : c * (a + b * v ^ (2 : ℕ)) * ((c + d * v ^ (2 : ℕ))⁻¹ * a⁻¹) = B v := by
    simp [B, A, C, div_eq_mul_inv, mul_comm]
  refine ⟨?_, ?_⟩
  · filter_upwards [near] with v ⟨hAv, hCv⟩
    have hC0 : C v ≠ 0 := K.ne_zero _ _ hCv
    have hA0 : A v ≠ 0 := K.ne_zero _ _ hAv
    have hB0 : B v ≠ 0 := div_ne_zero (mul_ne_zero hc hA0) (mul_ne_zero ha hC0)
    have hBv : (PowerExtension.realWithHeads E).powDefined (B v) k := K.int_defined _ _ hB0
    have hCn : (PowerExtension.realWithHeads E).powDefined (C v) ((2 : ℝ)⁻¹ + k) := by
      rw [show (2 : ℝ)⁻¹ + (k : ℝ) = -(q + 1) by linear_combination hq']
      exact real_pow_defined_inv_order (K.defined_of_eq_add_int 1 hCv (by simp))
    have hd1 := rpow_ne_zero_of_defined hBv
    have hd2 := rpow_ne_zero_of_defined hCn
    have hhead := terminating_gauss_domain_real (z := z v) hb hkpos.le
    change c + d * v ^ (2 : ℕ) ≠ 0 at hC0
    have hAn : (PowerExtension.realWithHeads E).powDefined (a + b * v ^ (2 : ℕ)) k := hAv
    have hCn' : (PowerExtension.realWithHeads E).powDefined (c + d * v ^ (2 : ℕ)) ((2 : ℝ)⁻¹ + k) := hCn
    simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      K.pow_two, K.pow_neg_one, two_ne_zero, H.dom, ea, eb, ec, ed, hp, eq, heZ, h3, heB, ha, hc, hAn, hCn', hBv, hC0, hd1, hd2, hhead]
    exact .inl ⟨hd1, hd2⟩
  ·
    have dX : HasDerivAt (fun v : ℝ => v ^ (2 : ℕ)) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have eX : t * (2 * t) = (2 : ℝ) * t ^ (2 : ℕ) := by ring
    have main := hasDerivAt_real_binomial_pair_terminating_gauss (b := b) k ha hc (by norm_num : (2 : ℝ) ≠ 0)
      hq hb dX eX near.self_of_nhds.2 hkpos.le
    refine (main.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, evalWithPowers, K.pow_two, ea, eb, ec, ed, hp, eq]
      change _ = (A t) ^ (k : ℝ) * (C t) ^ q
      rw [Real.rpow_intCast]
    · filter_upwards [near] with v ⟨hAv, hCv⟩
      have hA0 : A v ≠ 0 := K.ne_zero _ _ hAv
      have hC0 : C v ≠ 0 := K.ne_zero _ _ hCv
      simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, evalWithPowers, evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, two_ne_zero, H.head, ea, eb, ec, ed, hp, eq, heZ, heB, h3]
      have hz : (a * d - b * c) * v ^ (2 : ℕ) / (a * (c + d * v ^ (2 : ℕ))) = z v := by simp only [z, C]; ring
      rw [hz]
      change v * (A v ^ (k : ℝ)) * ((C v ^ ((2 : ℝ)⁻¹ + (k : ℝ)))⁻¹ * ((B v ^ (k : ℝ))⁻¹ * c⁻¹)) *
          realHypergeometric2F1 ((2 : ℝ)⁻¹) (-(k : ℝ)) ((2 : ℝ)⁻¹ + 1) (z v) =
        (a ^ k / c ^ (k + 1)) * (v * C v ^ (-(2 : ℝ)⁻¹) * realHypergeometric2F1 ((2 : ℝ)⁻¹) (-(k : ℝ)) ((2 : ℝ)⁻¹ + 1) (z v))
      have hsplit : C v ^ ((2 : ℝ)⁻¹ + (k : ℝ)) = C v ^ (2 : ℝ)⁻¹ * C v ^ k :=
        K.pow_eq_pow_mul_zpow k hC0 rfl
      have hNdef : (PowerExtension.realWithHeads E).powDefined (C v) (2 : ℝ)⁻¹ := by
        rw [show (2 : ℝ)⁻¹ = -(q + ((k + 1 : ℤ) : ℝ)) by push_cast; linarith]
        exact real_pow_defined_inv_order (K.defined_of_eq_add_int (k + 1) hCv rfl)
      have hinv : C v ^ (-(2 : ℝ)⁻¹) = (C v ^ (2 : ℝ)⁻¹)⁻¹ := by
        rcases hNdef with h | ⟨_, j, hj⟩
        · exact Real.rpow_neg h.le _
        · rw [hj, ← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
      rw [Real.rpow_intCast, Real.rpow_intCast, hsplit, hinv, zpow_add₀ hc, zpow_one]
      dsimp only [B]
      rw [div_zpow, mul_zpow, mul_zpow]
      have hpow : C v ^ (2 : ℝ)⁻¹ ≠ 0 := rpow_ne_zero_of_defined hNdef
      field_simp [zpow_ne_zero _ ha, zpow_ne_zero _ hc, zpow_ne_zero _ hA0, zpow_ne_zero _ hC0, hpow]

/-- The chart admits the negative real normalization ratio at `x = 1`. -/
theorem rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries_instance_real :
    let env : String → ℝ := fun s => if s = "a" then -1 else if s = "b" then 3 else if s = "q" then -(5 / 2) else if s = "c" ∨ s = "n" then 2 else 1
    (∀ c ∈ rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" 1) rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries.body := by
  norm_num [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormWithRealTerminatingSeries, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, Real.rpow_natCast, Real.one_rpow]

end OSR.Rubi
