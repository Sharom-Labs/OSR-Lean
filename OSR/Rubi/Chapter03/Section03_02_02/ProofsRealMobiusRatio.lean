module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules001To019
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_02_02.ProofsRules005To006OfTwoLinearPowersBySubstitution
import OSR.Toolkit.LogarithmRatios
import OSR.Toolkit.PowerWeight

@[expose] public noncomputable section

/-! # Real Möbius substitution at arbitrary balanced inner orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_ratio_power (E : HeadInterpretation ℝ) {e u v n mn : ℝ} (hs : n + mn = 0)
    (hu : (PowerExtension.realWithHeads E).powDefined u n) (hv : (PowerExtension.realWithHeads E).powDefined v mn) :
    (PowerExtension.realWithHeads E).powDefined (u * v⁻¹) n ∧
    e * (PowerExtension.realWithHeads E).pow u n * (PowerExtension.realWithHeads E).pow v mn =
      e * (PowerExtension.realWithHeads E).pow (u * v⁻¹) n := by
  have K := PowerDerivativeLaws.realWithHeads E
  by_cases h : ∃ k : ℤ, n = k
  · obtain ⟨k, hk⟩ := h
    exact ⟨hk ▸ K.int_defined _ k (mul_ne_zero (K.ne_zero _ _ hu) (inv_ne_zero (K.ne_zero _ _ hv))),
      mul_pow_mul_pow_eq_ratio_pow_int K hk hs⟩
  have hu0 : 0 < u := by rcases hu with h | ⟨_, k, hk⟩; exact h; exact (‹¬ ∃ k : ℤ, n = k› ⟨k, hk⟩).elim
  have hv0 : 0 < v := by
    rcases hv with h | ⟨_, k, hk⟩; exact h
    exact (h ⟨-k, by push_cast; linear_combination hs - hk⟩).elim
  refine ⟨.inl (mul_pos hu0 (inv_pos.mpr hv0)), ?_⟩
  have hmn : mn = -n := by linarith
  change e * u ^ n * v ^ mn = e * (u * v⁻¹) ^ n
  rw [hmn, Real.mul_rpow hu0.le (inv_nonneg.mpr hv0.le), Real.inv_rpow hv0.le, Real.rpow_neg hv0.le]
  ring

def rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder : CalculusRule :=
  { rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution with
    id := "integration.rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder"
    legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:6"
    conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .or (.int (.var "m")) (.gt (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "g")) (.var "i")) (.int 0))] }

def rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder.heads : List HeadSemantics := []

private theorem real_mobius_at_any_inner_order (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      "x" rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder.conditions rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder.body rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder.result rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder.integrals rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder.substs := by
  have L := InterpretationLaws.realWithHeads E
  have K := L.pow
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hp := fun c h => (L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (hc c h)
  simp [rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder, TermIsDefined, exprValue, ConditionHolds] at hp
  obtain ⟨hs, h0, hq, hr, hm, hb, hd, hmDomain⟩ := hp
  have hmDomain' : (∃ k, (FieldInterpretation.real.withHeadInterpretation E).toInt? (env "m") = some k) ∨ (FieldInterpretation.real.withHeadInterpretation E).lt 0 (env "b" * env "d" * env "g" * env "i") :=
    hmDomain.imp (fun ⟨k, hk⟩ => ⟨k, (intValue?_eq_some_iff _ _).2 hk⟩) id
  refine ⟨fun v => env "d" ^ 2 * (PowerExtension.realWithHeads E).pow (env "g" * (env "a" + env "b" * v) * (env "b")⁻¹) (env "m") *
      (((PowerExtension.realWithHeads E).pow ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "m"))⁻¹ *
        (((PowerExtension.realWithHeads E).pow (env "i" * (env "c" + env "d" * v) * (env "d")⁻¹) (env "m"))⁻¹ *
          ((env "b" * env "c" + -(env "a" * env "d"))⁻¹ * (env "i" ^ 2)⁻¹))),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v hF => ?_⟩
  simp only [rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder, rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  obtain ⟨⟨h1, h2⟩, ⟨⟨hu₁, hv₁⟩, hl⟩, hlog⟩ := hF
  have hv := K.ne_zero _ _ hv₁
  have hY := Section03_02_02.real_powDefined_linear_ratio E hq hr hm hb hd hmDomain' h1 h2
  obtain ⟨hn, hLog⟩ := real_ratio_power E hs hu₁ hv₁
  rw [hLog] at hl hlog ⊢
  rw [(linear_eq_const_mul_linear_of_proportional v hb hq).trans (mul_right_comm _ _ _)] at h1 ⊢
  rw [(linear_eq_const_mul_linear_of_proportional v hd hr).trans (mul_right_comm _ _ _)] at h2 ⊢
  obtain ⟨h3, h4⟩ := pow_eq_inv_pow_mul_sq_of_add_two K L.alg hm h2
  have hi := left_ne_zero_of_mul (left_ne_zero_of_mul (K.ne_zero _ _ h3))
  have p3 := L.alg.ne_zero _ _ h3
  have p1 := L.alg.ne_zero _ _ hY
  refine ⟨hasDerivAt_scaled_linear_ratio_powers_eq_zero K L.alg _ h1 h3 hY, hv, fun E hE hx => ?_, ⟨hY, ⟨hn, hl⟩, hlog⟩, _,
    hasStrictDerivAt_linear_div_linear _ _ hv, mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [AssignmentsAgreeExceptAt] at hE
    simp only [hE, hx, ne_eq, String.reduceEq, not_false_eq_true, and_true]
    exact ⟨⟨hb, h1⟩, ⟨⟨hd, h3⟩, hv, hY⟩, ⟨⟨hi, h0⟩, p3⟩, p1⟩
  · rw [h4]
    generalize (PowerExtension.realWithHeads E).pow (env "A" + _) (env "p") = T
    generalize (PowerExtension.realWithHeads E).pow (env "i" * _ * _) (env "m") = X at p3 ⊢
    generalize (PowerExtension.realWithHeads E).pow (_ * (env "c" + env "d" * v)⁻¹) (env "m") = Y at p1 ⊢
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    field_simp

theorem rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder_holds_real : rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder.HoldsForAllExponentsWithHeads rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder.heads], fun E _ => real_mobius_at_any_inner_order E⟩

/-- At x=1 the affine arguments are positive, with n=m=1/2. -/
def realMobiusRatioSample (s : String) : ℝ :=
  if s = "a" ∨ s = "f" ∨ s = "B" then 0 else if s = "m" ∨ s = "n" then 1/2
  else if s = "mn" then -(1/2) else if s = "q" then -(5/2) else 1

theorem rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder_instance_real :
    (∀ c ∈ rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder.conditions, ConditionHoldsWithPowers .real .real realMobiusRatioSample c) ∧
    ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update realMobiusRatioSample "x" v) rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder, realMobiusRatioSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    have hY := add_pos zero_lt_one hv
    have hprod : 0 < v ^ (1/2 : ℝ) * (1+v) ^ (-(1/2) : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hv _) (Real.rpow_pos_of_pos hY _)
    norm_num [rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAtAnyInnerOrder, rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, realMobiusRatioSample, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, hv, hY, hprod]

end OSR.Rubi
