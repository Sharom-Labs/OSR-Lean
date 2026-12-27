module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_04.StatedRules012To016
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.FlatSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.3.4: substitution of a quotient by a binomial

Rules with `y = x^(m + 1)/(α + β x^n)`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_03_04Rule013BinomialOverXPowerSumSubstitution_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.conditions rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.body rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.excluded := by
  refine L.excluded_point_isolated fun env hc t hF => ?_
  simp only [rubi01_03_04Rule013BinomialOverXPowerSumSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, h1, h2, s0, A0, B0, n0⟩ := hc
  have hn : ∀ᶠ v in 𝓝 t, P.powDefined v n := hF.mono fun v hv => hv.1
  have h3 := hn.self_of_nhds
  have t0 := L.pow.ne_zero _ _ h3
  have hd : HasDerivAt (fun v => A * (n + -1 * 1) + -1 * B * P.pow v n) (-1 * B * (n * P.pow t n * 1 / t)) t :=
    (((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id t) h3).const_mul (-1 * B)).const_add (A * (n + -1 * 1))).hasDerivAt
  have h4 := eventually_ne_zero_of_hasDerivAt hd fun _ => mul_ne_zero (mul_ne_zero (by norm_num) B0)
    (div_ne_zero (mul_ne_zero (mul_ne_zero n0 (L.alg.ne_zero _ _ h3)) one_ne_zero) t0)
  filter_upwards [h4, hn.filter_mono nhdsWithin_le_nhds] with v h5 h6
  exact ⟨h6, h5⟩

theorem rubi01_03_04Rule013BinomialOverXPowerSumSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.conditions (undefinedAtZerosOf rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.body rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.excluded) rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.result rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.integrals rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.substs := by
  refine L.substitution_holds_allowing_zero_derivative (F := rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.body) (fun ρ => ∀ e ∈ rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.excluded, exprValue I P ρ e ≠ 0) (by decide) (fun ρ h => ?_) (fun ρ => ?_)
    fun env hc t hF => ?_
  · obtain ⟨h1, h2⟩ := (definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1 h
    exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1, fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (h2 e he).2⟩
  · rw [evalWithPowers_excludedExpressionsNonzero]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
  simp only [rubi01_03_04Rule013BinomialOverXPowerSumSubstitution, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "A" = A, env "B" = B, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, h1, h2, s0, A0, B0, n0⟩ := hc
  have hN := hF.self_of_nhds
  obtain ⟨⟨h3, ⟨-, h4⟩, D0⟩, E0⟩ := hN
  have t0 := L.pow.ne_zero _ _ h3
  have h5 : A * (n + -1 * 1) * c + 2 * a * B = 0 :=
    (mul_eq_zero.1 (show B * (A * (n + -1 * 1) * c + 2 * a * B) = 0 by linear_combination A * (n + -1 * 1) * h2 + 2 * h1)).resolve_left B0
  have e3 : P.pow t (2 * n) = P.pow t n ^ 2 := by
    rw [show 2 * n = n + n by ring, (L.alg.add _ _ _ h3 h3).2, sq]
  have hp1 : ∀ {p v : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id _) h
  have hE : HasStrictDerivAt (fun w => A * (n + -1 * 1) + -1 * B * P.pow w n) (-1 * B * (n * P.pow t n * 1 / t)) t :=
    ((hp1 h3).const_mul (-1 * B)).const_add (A * (n + -1 * 1))
  have hd : HasDerivAt (fun w => w * (A * (n + -1 * 1) + -1 * B * P.pow w n)⁻¹)
      ((n + -1 * 1) * (A + B * P.pow t n) * ((A * (n + -1 * 1) + -1 * B * P.pow t n) ^ 2)⁻¹) t := by
    refine ((hasStrictDerivAt_id t).hasDerivAt.fun_mul (hE.hasDerivAt.fun_inv E0)).congr_deriv ?_
    simp only [id]
    generalize P.pow t n = T at E0 ⊢
    field_simp
    ring
  rw [e3] at D0 ⊢
  have key : a + A ^ 2 * b * (n + -1 * 1) ^ 2 * (t * (A * (n + -1 * 1) + -1 * B * P.pow t n)⁻¹) ^ 2 =
      A ^ 2 * (n + -1 * 1) ^ 2 * (a + b * t ^ 2 + c * P.pow t n + d * P.pow t n ^ 2) * ((A * (n + -1 * 1) + -1 * B * P.pow t n) ^ 2)⁻¹ := by
    generalize P.pow t n = T at E0 ⊢
    have e4 : a * (A * (n + -1 * 1) + -1 * B * T) ^ 2 + A ^ 2 * b * (n + -1 * 1) ^ 2 * t ^ 2 =
        A ^ 2 * (n + -1 * 1) ^ 2 * (a + b * t ^ 2 + c * T + d * T ^ 2) := by
      linear_combination T ^ 2 * h1 - A * (n + -1 * 1) * T * h5
    generalize A * (n + -1 * 1) + -1 * B * T = E at E0 e4 ⊢
    rw [← e4]
    field_simp
  have k0 : a + A ^ 2 * b * (n + -1 * 1) ^ 2 * (t * (A * (n + -1 * 1) + -1 * B * P.pow t n)⁻¹) ^ 2 ≠ 0 := by
    rw [key]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 A0) (pow_ne_zero 2 s0)) D0) (inv_ne_zero (pow_ne_zero 2 E0))
  refine ⟨A ^ 2 * (n + -1 * 1), _, hF.mono fun v hv => ⟨⟨hv.1.1, hv.2⟩, rfl⟩, hd, ?_, ?_⟩
  · exact (show Continuous fun u : 𝕜 => a + A ^ 2 * b * (n + -1 * 1) ^ 2 * u ^ 2 by fun_prop).continuousAt.eventually_ne k0
  · rw [key]
    generalize a + b * t ^ 2 + c * P.pow t n + d * P.pow t n ^ 2 = D at D0 ⊢
    generalize A * (n + -1 * 1) + -1 * B * P.pow t n = E at E0 ⊢
    generalize n + -1 * 1 = s at s0 ⊢
    field_simp

theorem rubi01_03_04Rule013BinomialOverXPowerSumSubstitution_holds_real : rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.HoldsForAllExponentsWithHeads rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.heads], fun E _ => ⟨rubi01_03_04Rule013BinomialOverXPowerSumSubstitution_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi01_03_04Rule013BinomialOverXPowerSumSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi01_03_04Rule013BinomialOverXPowerSumSubstitution_holds_complex : rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.HoldsForAllExponentsWithHeads rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule013BinomialOverXPowerSumSubstitution.heads], fun E _ => ⟨rubi01_03_04Rule013BinomialOverXPowerSumSubstitution_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi01_03_04Rule013BinomialOverXPowerSumSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

theorem rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.conditions rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.body rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.excluded := by
  refine L.excluded_point_isolated fun env hc t hF => ?_
  simp only [rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "n" = n, env "a" = a, env "b" = b, env "k" = k, env "c" = c, env "d" = d, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, rfl, h1, h2, m0, s0, A0, B0, n0⟩ := hc
  have hn : ∀ᶠ v in 𝓝 t, P.powDefined v n := hF.mono fun v hv => hv.1.2
  have h3 := hn.self_of_nhds
  have t0 := L.pow.ne_zero _ _ h3
  have hd : HasDerivAt (fun v => A * (m + -1 * n + 1) + B * (m + 1) * P.pow v n) (B * (m + 1) * (n * P.pow t n * 1 / t)) t :=
    (((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id t) h3).const_mul (B * (m + 1))).const_add (A * (m + -1 * n + 1))).hasDerivAt
  have h4 := eventually_ne_zero_of_hasDerivAt hd fun _ => mul_ne_zero (mul_ne_zero B0 m0)
    (div_ne_zero (mul_ne_zero (mul_ne_zero n0 (L.alg.ne_zero _ _ h3)) one_ne_zero) t0)
  filter_upwards [h4, hn.filter_mono nhdsWithin_le_nhds] with v h5 h6
  exact ⟨h6, h5⟩

theorem rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.conditions (undefinedAtZerosOf rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.body rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.excluded) rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.result rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.integrals rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.substs := by
  refine L.substitution_holds_allowing_zero_derivative (F := rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.body) (fun ρ => ∀ e ∈ rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.excluded, exprValue I P ρ e ≠ 0) (by decide) (fun ρ h => ?_) (fun ρ => ?_)
    fun env hc t hF => ?_
  · obtain ⟨h1, h2⟩ := (definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1 h
    exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1, fun e he => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ (h2 e he).2⟩
  · rw [evalWithPowers_excludedExpressionsNonzero]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
  simp only [rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "n" = n, env "a" = a, env "b" = b, env "k" = k, env "c" = c, env "d" = d, env "n2" = n2 at hc hF ⊢
  obtain ⟨rfl, rfl, h1, h2, m0, s0, A0, B0, n0⟩ := hc
  have hN := hF.self_of_nhds
  obtain ⟨⟨⟨h6, h3⟩, ⟨⟨-, -⟩, h4⟩, D0⟩, E0⟩ := hN
  have t0 := L.pow.ne_zero _ _ h3
  have hX : ∀ {v : 𝕜}, P.powDefined v m → P.powDefined v (m + 1) := fun h =>
    L.pow.defined_of_eq_add_int 1 h (by push_cast; rfl)
  have e1 : P.pow t m = P.pow t (m + 1) * t⁻¹ := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := m + 1) (-1) t0 (by push_cast; ring), zpow_neg_one]
  have e2 : P.pow t (2 * (m + 1)) = P.pow t (m + 1) ^ 2 := by
    rw [show 2 * (m + 1) = (m + 1) + (m + 1) by ring, (L.alg.add _ _ _ (hX h6) (hX h6)).2, sq]
  have h5 : A * (m + -1 * n + 1) * c + -2 * a * B * (m + 1) = 0 :=
    (mul_eq_zero.1 (show B * (m + 1) * (A * (m + -1 * n + 1) * c + -2 * a * B * (m + 1)) = 0 by
      linear_combination A * (m + -1 * n + 1) * h2 + -2 * h1)).resolve_left (mul_ne_zero B0 m0)
  have e3 : P.pow t (2 * n) = P.pow t n ^ 2 := by
    rw [show 2 * n = n + n by ring, (L.alg.add _ _ _ h3 h3).2, sq]
  have hp1 : ∀ {p v : 𝕜}, P.powDefined v p → HasStrictDerivAt (fun w => P.pow w p) (p * P.pow v p * 1 / v) v :=
    fun h => hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id _) h
  have hE : HasStrictDerivAt (fun w => A * (m + -1 * n + 1) + B * (m + 1) * P.pow w n) (B * (m + 1) * (n * P.pow t n * 1 / t)) t :=
    ((hp1 h3).const_mul (B * (m + 1))).const_add (A * (m + -1 * n + 1))
  have hd : HasDerivAt (fun w => P.pow w (m + 1) * (A * (m + -1 * n + 1) + B * (m + 1) * P.pow w n)⁻¹)
      ((m + 1) * (m + -1 * n + 1) * P.pow t (m + 1) * (A + B * P.pow t n) * t⁻¹ * ((A * (m + -1 * n + 1) + B * (m + 1) * P.pow t n) ^ 2)⁻¹) t := by
    refine ((hp1 (hX h6)).hasDerivAt.fun_mul (hE.hasDerivAt.fun_inv E0)).congr_deriv ?_
    generalize P.pow t n = T at E0 ⊢
    field_simp
    ring
  rw [e3, e2] at D0 ⊢
  have key : a + A ^ 2 * b * (m + -1 * n + 1) ^ 2 * (P.pow t (m + 1) * (A * (m + -1 * n + 1) + B * (m + 1) * P.pow t n)⁻¹) ^ 2 =
      A ^ 2 * (m + -1 * n + 1) ^ 2 * (a + b * P.pow t (m + 1) ^ 2 + c * P.pow t n + d * P.pow t n ^ 2) * ((A * (m + -1 * n + 1) + B * (m + 1) * P.pow t n) ^ 2)⁻¹ := by
    generalize P.pow t n = T at E0 ⊢
    generalize P.pow t (m + 1) = X
    have e4 : a * (A * (m + -1 * n + 1) + B * (m + 1) * T) ^ 2 + A ^ 2 * b * (m + -1 * n + 1) ^ 2 * X ^ 2 =
        A ^ 2 * (m + -1 * n + 1) ^ 2 * (a + b * X ^ 2 + c * T + d * T ^ 2) := by
      linear_combination T ^ 2 * h1 - A * (m + -1 * n + 1) * T * h5
    generalize A * (m + -1 * n + 1) + B * (m + 1) * T = E at E0 e4 ⊢
    rw [← e4]
    field_simp
  have k0 : a + A ^ 2 * b * (m + -1 * n + 1) ^ 2 * (P.pow t (m + 1) * (A * (m + -1 * n + 1) + B * (m + 1) * P.pow t n)⁻¹) ^ 2 ≠ 0 := by
    rw [key]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 A0) (pow_ne_zero 2 s0)) D0) (inv_ne_zero (pow_ne_zero 2 E0))
  refine ⟨A ^ 2 * (m + -1 * n + 1) * (m + 1)⁻¹, _, hF.mono fun v hv => ⟨⟨hX hv.1.1.1, hv.1.1.2, hv.2⟩, m0, rfl⟩, hd, ?_, ?_⟩
  · exact (show Continuous fun u : 𝕜 => a + A ^ 2 * b * (m + -1 * n + 1) ^ 2 * u ^ 2 by fun_prop).continuousAt.eventually_ne k0
  · rw [key, e1]
    generalize a + b * P.pow t (m + 1) ^ 2 + c * P.pow t n + d * P.pow t n ^ 2 = D at D0 ⊢
    generalize A * (m + -1 * n + 1) + B * (m + 1) * P.pow t n = E at E0 ⊢
    generalize m + -1 * n + 1 = s at s0 ⊢
    generalize m + 1 = M at m0 ⊢
    field_simp

theorem rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution_holds_real : rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.HoldsForAllExponentsWithHeads rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.heads], fun E _ => ⟨rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution_holds_complex : rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.HoldsForAllExponentsWithHeads rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution.heads], fun E _ => ⟨rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi01_03_04Rule014XPowerTimesBinomialOverXPowerSumSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

end OSR.Rubi
