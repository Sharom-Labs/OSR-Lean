module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules008To009
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Hypergeometric2F1Range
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
def rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries : CalculusRule := { rubi01_01_03_03Rule009TwoBinomialPowersClosedForm with
  id := "integration.rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries"
  legacyId := rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.legacyId
  conditions := rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.conditions ++ [.int (.var "p"), .gt (.var "p") (.int 0),
    .or (.nint (.pow (.var "n") (.int (-1)))) (.gt (.pow (.var "n") (.int (-1))) (.int 0))] }

def rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries.heads : List HeadSemantics := rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.heads

theorem rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries_holds_real :
    rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries.heads .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  let K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries.heads, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.heads]) hE
  have hcs' : ∀ c ∈ rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c :=
    fun c h => hcs c (List.mem_append_left _ h)
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "p")) (List.mem_append_right _ (by simp))
  have hp : env "p" = k := (intValue?_eq_some_iff _ _).1 hk
  have hkpos : 0 < k := by
    have hh := hcs (.gt (.var "p") (.int 0)) (List.mem_append_right _ (by simp))
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, hp] using hh
  have ha := ne_zero_of_conditionHoldsWithPowers hcs' "a" (by simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm])
  have hc := ne_zero_of_conditionHoldsWithPowers hcs' "c" (by simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm])
  have hn := ne_zero_of_conditionHoldsWithPowers hcs' "n" (by simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm])
  have hq := hcs' _ (show rubi01_01_03_03Rule009TwoBinomialPowersClosedForm.conditions[1] ∈ _ from List.mem_cons_of_mem _ List.mem_cons_self)
  simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hp] at hq
  have hNonres := hcs (.or (.nint (.pow (.var "n") (.int (-1)))) (.gt (.pow (.var "n") (.int (-1))) (.int 0))) (List.mem_append_right _ (by simp))
  have hb : ¬IsNonpositiveInteger (env "n")⁻¹ := by
    apply H.not_isNonpositiveInteger_of_ne_intCast_or_pos
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hn] at hNonres
    exact hNonres.imp (fun h j hj => h j ((intValue?_eq_some_iff _ _).2 hj)) id
  generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d, eq : env "q" = q, en : env "n" = n at *
  let A := fun v : ℝ => a + b * v ^ n
  let C := fun v : ℝ => c + d * v ^ n
  let B := fun v => c * A v / (a * C v)
  let z := fun v => -(b * c - a * d) * v ^ n / (a * C v)
  have near : ∀ᶠ v in 𝓝 t,
      (PowerExtension.realWithHeads E).powDefined v n ∧ (PowerExtension.realWithHeads E).powDefined (A v) k ∧
      (PowerExtension.realWithHeads E).powDefined (C v) q := by
    filter_upwards [hF] with v hv
    have h := hv
    simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, DefinedWithPowers, evalWithPowers, K.pow_two, ea, eb, ec, ed, hp, eq, en] at h
    exact ⟨h.1.1, h.1.2, h.2.2⟩
  have hq' : q + 1 = -(n⁻¹ + k) := by
    apply (mul_left_cancel₀ hn)
    rw [mul_add, mul_neg, mul_add, mul_inv_cancel₀ hn]
    linear_combination hq
  have heZ (v : ℝ) : (a * d + -(b * c)) * v ^ n * ((c + d * v ^ n)⁻¹ * a⁻¹) = z v := by
    simp only [z, C, div_eq_mul_inv, mul_inv_rev]; ring
  have heB (v : ℝ) : c * (a + b * v ^ n) * ((c + d * v ^ n)⁻¹ * a⁻¹) = B v := by
    simp [B, A, C, div_eq_mul_inv, mul_comm]
  refine ⟨?_, ?_⟩
  · filter_upwards [near] with v ⟨hXv, hAv, hCv⟩
    have hC0 : C v ≠ 0 := K.ne_zero _ _ hCv
    have hA0 : A v ≠ 0 := K.ne_zero _ _ hAv
    have hB0 : B v ≠ 0 := div_ne_zero (mul_ne_zero hc hA0) (mul_ne_zero ha hC0)
    have hBv : (PowerExtension.realWithHeads E).powDefined (B v) k := K.int_defined _ _ hB0
    have hCn : (PowerExtension.realWithHeads E).powDefined (C v) (n⁻¹ + k) := by
      rw [show n⁻¹ + (k : ℝ) = -(q + 1) by linear_combination hq']
      exact real_pow_defined_inv_order (K.defined_of_eq_add_int 1 hCv (by simp))
    have hd1 := rpow_ne_zero_of_defined hBv
    have hd2 := rpow_ne_zero_of_defined hCn
    have hhead := terminating_gauss_domain_real (z := z v) hb hkpos.le
    change c + d * v ^ n ≠ 0 at hC0
    have hAn : (PowerExtension.realWithHeads E).powDefined (a + b * v ^ n) k := hAv
    have hCn' : (PowerExtension.realWithHeads E).powDefined (c + d * v ^ n) (n⁻¹ + k) := hCn
    simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      K.pow_neg_one, hn, H.dom, ea, eb, ec, ed, en, hp, eq, realWithHeads_pow_eq, heZ, add_comm (1 : ℝ) n⁻¹, heB, ha, hc, hXv, hAn, hCn', hBv, hC0, hd1, hd2, hhead]
    exact .inl ⟨by simpa only [Real.rpow_intCast] using hd1, hd2⟩
  ·
    have hXt := near.self_of_nhds.1
    have dX := K.hasDerivAt_pow_div hXt
    have eX : t * (n * t ^ n / t) = n * t ^ n := by field_simp [K.ne_zero _ _ hXt]
    have main := hasDerivAt_real_binomial_pair_terminating_gauss (b := b) k ha hc hn
      hq hb dX eX near.self_of_nhds.2.2 hkpos.le
    refine (main.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, evalWithPowers, K.pow_two, ea, eb, ec, ed, en, hp, eq]
      change _ = (A t) ^ (k : ℝ) * (C t) ^ q
      rw [Real.rpow_intCast]
      rfl
    · filter_upwards [near] with v ⟨hXv, hAv, hCv⟩
      have hA0 : A v ≠ 0 := K.ne_zero _ _ hAv
      have hC0 : C v ≠ 0 := K.ne_zero _ _ hCv
      simp [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, hn, H.head, ea, eb, ec, ed, en, hp, eq, realWithHeads_pow_eq, heZ, heB, add_comm (1 : ℝ) n⁻¹]
      have hz : (a * d - b * c) * v ^ n / (a * (c + d * v ^ n)) = z v := by simp only [z, C]; ring
      rw [hz]
      change v * (A v ^ k) * ((C v ^ (n⁻¹ + (k : ℝ)))⁻¹ * ((B v ^ k)⁻¹ * c⁻¹)) *
          realHypergeometric2F1 (n⁻¹) (-(k : ℝ)) (n⁻¹ + 1) (z v) =
        (a ^ k / c ^ (k + 1)) * (v * C v ^ (-n⁻¹) * realHypergeometric2F1 (n⁻¹) (-(k : ℝ)) (n⁻¹ + 1) (z v))
      have hsplit : C v ^ (n⁻¹ + (k : ℝ)) = C v ^ n⁻¹ * C v ^ k :=
        K.pow_eq_pow_mul_zpow k hC0 rfl
      have hNdef : (PowerExtension.realWithHeads E).powDefined (C v) n⁻¹ := by
        rw [show n⁻¹ = -(q + ((k + 1 : ℤ) : ℝ)) by push_cast; linarith]
        exact real_pow_defined_inv_order (K.defined_of_eq_add_int (k + 1) hCv rfl)
      have hinv : C v ^ (-n⁻¹) = (C v ^ n⁻¹)⁻¹ := by
        rcases hNdef with h | ⟨_, j, hj⟩
        · exact Real.rpow_neg h.le _
        · rw [hj, ← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
      rw [hsplit, hinv, zpow_add₀ hc, zpow_one]
      dsimp only [B]
      rw [div_zpow, mul_zpow, mul_zpow]
      have hpow : C v ^ n⁻¹ ≠ 0 := rpow_ne_zero_of_defined hNdef
      field_simp [zpow_ne_zero _ ha, zpow_ne_zero _ hc, zpow_ne_zero _ hA0, zpow_ne_zero _ hC0, hpow]

/-- The chart admits the negative real normalization ratio at `x = 1`. -/
theorem rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries_instance_real :
    let env : String → ℝ := fun s => if s = "a" then -1 else if s = "b" then 3 else if s = "q" then -(5 / 2) else if s = "c" ∨ s = "n" then 2 else 1
    (∀ c ∈ rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" 1) rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries.body := by
  norm_num [rubi01_01_03_03Rule009TwoBinomialPowersClosedFormWithRealTerminatingSeries, rubi01_01_03_03Rule009TwoBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, Real.rpow_natCast, Real.one_rpow]

end OSR.Rubi
