module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReadsDerivative
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: substitutions `y = v(x)^A w(x)^B` for two unknown functions -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution.conditions rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution.body rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution.result rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution.integrals rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_two_unknown_functions rd (fun env => 1) (fun env => 1) (fun env => env "k")
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · rw [rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "m" = m at *
    have hv := h.2.1.1.2
    have hw := h.2.1.2.2
    have pv : P.powDefined v 1 ∧ P.pow v 1 = v := L.pow_one_exponent (L.pow.ne_zero _ _ hv)
    have pw : P.powDefined w 1 ∧ P.pow w 1 = w := L.pow_one_exponent (L.pow.ne_zero _ _ hw)
    obtain ⟨d, e⟩ := L.pow_mul_pow_pow_of_integer_exponent hc.1 pv.1 pw.1 (p := p) (q := p) (one_mul p).symm (one_mul p).symm
    have e2 : a + b * P.pow v p * P.pow w p = a + b * P.pow (P.pow v (1) * P.pow w (1)) (p) := by
      rw [e, mul_assoc]
    rw [e2] at h ⊢
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hv)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hw)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pw.2, and_true]; tauto, by tauto, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2]
    linear_combination -k * M * w * v' * i1 - k * M * v * w' * i2
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution] at hc ⊢
    read_powers at hc ⊢

theorem rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution.conditions rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution.body rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution.result rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution.integrals rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution.substs := by
  refine L.substitution_holds_for_two_unknown_functions rd (fun env => env "r" + 1) (fun env => 1) (fun env => env "k" * env "p" * (env "r" + 1)⁻¹)
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · rw [rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "q" = q, env "m" = m, env "r" = r at *
    obtain ⟨hpq, hr, ⟨-, hN⟩, -⟩ := hc
    have r1 : r + 1 ≠ 0 := fun h => hr (by linear_combination h)
    have hv := h.2.2
    have hw := h.1.2.1.2.2
    have pv := L.pow_succ_exponent hv
    have pw : P.powDefined w 1 ∧ P.pow w 1 = w := L.pow_one_exponent (L.pow.ne_zero _ _ hw)
    have hq : q = (1) * (p * (r + 1)⁻¹) := by
      field_simp
      linear_combination -hpq
    have hp : p = (r + 1) * (p * (r + 1)⁻¹) := by field_simp
    obtain ⟨d, e⟩ := L.pow_mul_pow_pow_of_integer_exponent hN pv.1 pw.1 (p := p) (q := q) hp hq
    have e2 : a + b * P.pow v p * P.pow w q = a + b * P.pow (P.pow v (r + 1) * P.pow w (1)) (p * (r + 1)⁻¹) := by
      rw [e, mul_assoc]
    rw [e2] at h ⊢
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hv)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hw)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pw.2, and_true]; tauto, by tauto, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2]
    linear_combination k * M * P.pow v r * 1 * (w * v' * hp + v * w' * hq - p * (r + 1)⁻¹ * ((r + 1) * w * v' * i1 + (1) * v * w' * i2))
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution] at hc ⊢
    read_powers at hc ⊢
    exact fun h => hc.2.1 (by linear_combination h)

theorem rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution.conditions rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution.body rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution.result rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution.integrals rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution.substs := by
  refine L.substitution_holds_for_two_unknown_functions rd (fun env => env "r" + 1) (fun env => env "s" + 1) (fun env => env "k" * env "p" * (env "r" + 1)⁻¹)
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · rw [rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "q" = q, env "m" = m, env "r" = r, env "s" = s at *
    obtain ⟨hpq, hr, ⟨-, hN⟩, -⟩ := hc
    have r1 : r + 1 ≠ 0 := fun h => hr (by linear_combination h)
    have hv := h.1.2.2
    have hw := h.2.2
    have pv := L.pow_succ_exponent hv
    have pw := L.pow_succ_exponent hw
    have hq : q = (s + 1) * (p * (r + 1)⁻¹) := by
      field_simp
      linear_combination -hpq
    have hp : p = (r + 1) * (p * (r + 1)⁻¹) := by field_simp
    obtain ⟨d, e⟩ := L.pow_mul_pow_pow_of_integer_exponent hN pv.1 pw.1 (p := p) (q := q) hp hq
    have e2 : a + b * P.pow v p * P.pow w q = a + b * P.pow (P.pow v (r + 1) * P.pow w (s + 1)) (p * (r + 1)⁻¹) := by
      rw [e, mul_assoc]
    rw [e2] at h ⊢
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hv)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hw)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pw.2, and_true]; tauto, by tauto, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2]
    linear_combination k * M * P.pow v r * P.pow w s * (w * v' * hp + v * w' * hq - p * (r + 1)⁻¹ * ((r + 1) * w * v' * i1 + (s + 1) * v * w' * i2))
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution] at hc ⊢
    read_powers at hc ⊢
    exact fun h => hc.2.1 (by linear_combination h)

theorem rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.conditions rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.body rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.result rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.integrals rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.substs := by
  refine L.substitution_holds_for_two_unknown_functions rd (fun env => env "m" * env "p" + env "r" + 1) (fun env => 1) (fun env => -1 * env "k" * env "q")
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · rw [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "q" = q, env "m" = m, env "r" = r at *
    obtain ⟨hpq, hN, hm, -⟩ := hc
    have hvp : P.powDefined v p := h.1.2.1.1.2
    have hwq : P.powDefined w q := h.1.2.1.2.2
    have hM := h.1.2.2
    have hvr : P.powDefined v r := h.2.2
    have hA := L.pow_pow_mul_pow_of_integer_exponent hm hvp hvr rfl
    have pv := L.pow_succ_exponent hA.1
    have pw : P.powDefined w 1 ∧ P.pow w 1 = w := L.pow_one_exponent (L.pow.ne_zero _ _ hwq)
    have hp : -p = (m * p + r + 1) * (q) := by
      linear_combination -hpq
    have hq : q = (1) * (q) := by ring
    obtain ⟨d, e⟩ := L.pow_mul_pow_pow_of_integer_exponent hN pv.1 pw.1 hp hq
    have v0 := L.alg.ne_zero _ _ hvp
    have e2 : a * P.pow v p + b * P.pow w q =
        P.pow v p * (a + b * P.pow (P.pow v (m * p + r + 1) * P.pow w (1)) (q)) := by
      rw [e, (L.pow_neg_eq_inv_pow hvp rfl).2]
      field_simp
    rw [e2] at hM ⊢
    obtain ⟨f1, f2, f3⟩ := L.mul_pow_of_integer_exponent hm hM
    rw [f3]
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hvp)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hwq)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pw.2, and_true]; tauto, ⟨d, f1⟩, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2, hA.2]
    generalize P.pow (P.pow v p) m = Z
    linear_combination k * M * Z * P.pow v r * (-w * v' * hp - v * w' * hq + q * ((m * p + r + 1) * w * v' * i1 + (1) * v * w' * i2))
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution] at hc ⊢
    read_powers at hc ⊢

theorem rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.conditions rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.body rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.result rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.integrals rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.substs := by
  refine L.substitution_holds_for_two_unknown_functions rd (fun env => env "m" * env "p" + 1) (fun env => env "s" + 1) (fun env => -1 * env "k" * env "q" * (env "s" + 1)⁻¹)
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · rw [rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "q" = q, env "m" = m, env "s" = s at *
    obtain ⟨hpq, hs, ⟨-, hN⟩, hm, -⟩ := hc
    have s1 : s + 1 ≠ 0 := fun h => hs (by linear_combination h)
    have hvp : P.powDefined v p := h.1.2.1.1.2
    have hwq : P.powDefined w q := h.1.2.1.2.2
    have hM := h.1.2.2
    have hA := L.pow_pow_mul_pow_of_integer_exponent (e := m * p) hm hvp (L.pow_zero_exponent (L.pow.ne_zero _ _ hvp)).1 (add_zero _).symm
    rw [(L.pow_zero_exponent (L.pow.ne_zero _ _ hvp)).2, mul_one] at hA
    have pv := L.pow_succ_exponent hA.1
    have hw : P.powDefined w s := h.2.2
    have pw := L.pow_succ_exponent hw
    have hp : -p = (m * p + 1) * (q * (s + 1)⁻¹) := by
      field_simp
      linear_combination -hpq
    have hq : q = (s + 1) * (q * (s + 1)⁻¹) := by field_simp
    obtain ⟨d, e⟩ := L.pow_mul_pow_pow_of_integer_exponent hN pv.1 pw.1 hp hq
    have v0 := L.alg.ne_zero _ _ hvp
    have e2 : a * P.pow v p + b * P.pow w q =
        P.pow v p * (a + b * P.pow (P.pow v (m * p + 1) * P.pow w (s + 1)) (q * (s + 1)⁻¹)) := by
      rw [e, (L.pow_neg_eq_inv_pow hvp rfl).2]
      field_simp
    rw [e2] at hM ⊢
    obtain ⟨f1, f2, f3⟩ := L.mul_pow_of_integer_exponent hm hM
    rw [f3]
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hvp)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hwq)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pw.2, and_true]; tauto, ⟨⟨s1, d⟩, f1⟩, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2, hA.2]
    generalize P.pow (P.pow v p) m = Z
    linear_combination k * M * Z * P.pow w s * (-w * v' * hp - v * w' * hq + q * (s + 1)⁻¹ * ((m * p + 1) * w * v' * i1 + (s + 1) * v * w' * i2))
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution] at hc ⊢
    read_powers at hc ⊢
    exact fun h => hc.2.1 (by linear_combination h)

theorem rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution.conditions rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution.body rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution.result rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution.integrals rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution.substs := by
  refine L.substitution_holds_for_two_unknown_functions rd (fun env => env "m" * env "p" + env "r" + 1) (fun env => env "s" + 1) (fun env => -1 * env "k" * env "q" * (env "s" + 1)⁻¹)
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · rw [rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "q" = q, env "m" = m, env "r" = r, env "s" = s at *
    obtain ⟨hpq, hs, ⟨-, hN⟩, hm, -⟩ := hc
    have s1 : s + 1 ≠ 0 := fun h => hs (by linear_combination h)
    have hvp : P.powDefined v p := h.1.1.2.1.1.2
    have hwq : P.powDefined w q := h.1.1.2.1.2.2
    have hM := h.1.1.2.2
    have hvr : P.powDefined v r := h.1.2.2
    have hA := L.pow_pow_mul_pow_of_integer_exponent hm hvp hvr rfl
    have pv := L.pow_succ_exponent hA.1
    have hw : P.powDefined w s := h.2.2
    have pw := L.pow_succ_exponent hw
    have hp : -p = (m * p + r + 1) * (q * (s + 1)⁻¹) := by
      field_simp
      linear_combination -hpq
    have hq : q = (s + 1) * (q * (s + 1)⁻¹) := by field_simp
    obtain ⟨d, e⟩ := L.pow_mul_pow_pow_of_integer_exponent hN pv.1 pw.1 hp hq
    have v0 := L.alg.ne_zero _ _ hvp
    have e2 : a * P.pow v p + b * P.pow w q =
        P.pow v p * (a + b * P.pow (P.pow v (m * p + r + 1) * P.pow w (s + 1)) (q * (s + 1)⁻¹)) := by
      rw [e, (L.pow_neg_eq_inv_pow hvp rfl).2]
      field_simp
    rw [e2] at hM ⊢
    obtain ⟨f1, f2, f3⟩ := L.mul_pow_of_integer_exponent hm hM
    rw [f3]
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hvp)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hwq)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pw.2, and_true]; tauto, ⟨⟨s1, d⟩, f1⟩, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2, hA.2]
    generalize P.pow (P.pow v p) m = Z
    linear_combination k * M * Z * P.pow v r * P.pow w s * (-w * v' * hp - v * w' * hq + q * (s + 1)⁻¹ * ((m * p + r + 1) * w * v' * i1 + (s + 1) * v * w' * i2))
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution] at hc ⊢
    read_powers at hc ⊢
    exact fun h => hc.2.1 (by linear_combination h)

theorem rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution.conditions rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution.body rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution.result rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution.integrals rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_two_unknown_functions rd (fun env => 1) (fun env => env "m" * env "q" + 1) (fun env => env "k" * env "p")
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · rw [rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "q" = q, env "m" = m at *
    obtain ⟨hpq, hN, hm, -⟩ := hc
    have hvp : P.powDefined v p := h.2.1.1.2
    have hwq : P.powDefined w q := h.2.1.2.2
    have hM := h.2.2
    have hA := L.pow_pow_mul_pow_of_integer_exponent (e := m * q) hm hwq (L.pow_zero_exponent (L.pow.ne_zero _ _ hwq)).1 (add_zero _).symm
    rw [(L.pow_zero_exponent (L.pow.ne_zero _ _ hwq)).2, mul_one] at hA
    have pw := L.pow_succ_exponent hA.1
    have pv : P.powDefined v 1 ∧ P.pow v 1 = v := L.pow_one_exponent (L.pow.ne_zero _ _ hvp)
    have hq : -q = (m * q + 1) * p := by linear_combination -hpq
    obtain ⟨d, e⟩ := L.pow_mul_pow_pow_of_integer_exponent hN pv.1 pw.1 (one_mul p).symm hq
    have w0 := L.alg.ne_zero _ _ hwq
    have e2 : a * P.pow v p + b * P.pow w q =
        P.pow w q * (b + a * P.pow (P.pow v 1 * P.pow w (m * q + 1)) p) := by
      rw [e, (L.pow_neg_eq_inv_pow hwq rfl).2]
      field_simp
      ring
    rw [e2] at hM ⊢
    obtain ⟨f1, f2, f3⟩ := L.mul_pow_of_integer_exponent hm hM
    rw [f3]
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hvp)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hwq)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pv.2, and_true]; tauto, ⟨d, f1⟩, ?_⟩
    generalize P.pow (b + a * _) m = M
    rw [pv.2, pw.2, hA.2]
    generalize P.pow (P.pow w q) m = Z
    linear_combination k * M * Z * (v * w' * hq - p * (w * v' * i1 + (m * q + 1) * v * w' * i2))
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution] at hc ⊢
    read_powers at hc ⊢

theorem rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution.heads rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution.heads rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution.heads rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution.heads]) hE)⟩

theorem rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution.heads rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule030SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesFunctionPowerSubstitution.heads]) hE)⟩

theorem rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution.heads rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution.heads]) hE)⟩

theorem rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution.heads rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule031SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionTimesTwoFunctionPowersSubstitution.heads]) hE)⟩

theorem rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution.heads rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution.heads rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule032SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.heads rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.heads]) hE)⟩

theorem rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.heads rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.heads]) hE)⟩

theorem rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.heads rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.heads]) hE)⟩

theorem rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.heads rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule035SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.heads]) hE)⟩

theorem rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution.heads rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution.heads]) hE)⟩

theorem rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution.heads rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule036SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesTwoFunctionPowersSubstitution.heads]) hE)⟩

end

end OSR.Rubi
