module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules001To019
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules005To006
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.LogarithmRatios
import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Rubi 4.17.3.0, 3.2.2 #5: where `F` has a value, `(u/v) ^ m` must have one too, for `u = a + b x` and
`v = c + d x`. -/
theorem rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F : Expr} (hcs : ∀ c ∈ rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions, c ∈ cs)
    (hF : ∀ env : String → 𝕜, evalWithPowers I P env F = evalWithPowers I P env rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.body)
    (hy : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ v : 𝕜,
      DefinedWithPowers I P (Function.update env "x" v) F → DefinedWithPowers I P (Function.update env "x" v) rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.body ∧
        P.powDefined ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "m")) :
    SubstitutionHoldsForAllExponents I P rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.x cs F rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.result rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.integrals rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.substs := by
  have K := L.pow
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hy := hy env hc
  replace hc := fun c h => (L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (hc c (hcs c h))
  simp only [hF]
  suffices H : ∃ κ y : 𝕜 → 𝕜, ∀ v : 𝕜, P.powDefined ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "m") →
      DefinedWithPowers I P (Function.update env "x" v) rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.body → _ from
    let ⟨κ, y, h⟩ := H; ⟨κ, y, fun v hv => h v (hy v hv).2 (hy v hv).1⟩
  simp [rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, TermIsDefined, exprValue, ConditionHolds] at hc
  simp only [rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff]
  simp [TermIsDefined, exprValue, Expr.closed]
  obtain ⟨h0, hq, hr, hm, hb, hd⟩ := hc
  refine ⟨fun v => env "d" ^ 2 * P.pow (env "g" * (env "a" + env "b" * v) * (env "b")⁻¹) (env "m") *
      ((P.pow ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "m"))⁻¹ *
        ((P.pow (env "i" * (env "c" + env "d" * v) * (env "d")⁻¹) (env "m"))⁻¹ *
          ((env "b" * env "c" + -(env "a" * env "d"))⁻¹ * (env "i" ^ 2)⁻¹))),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v hY h1 h2 hv hn hl hp => ?_⟩
  rw [(linear_eq_const_mul_linear_of_proportional v hb hq).trans (mul_right_comm _ _ _)] at h1 ⊢
  rw [(linear_eq_const_mul_linear_of_proportional v hd hr).trans (mul_right_comm _ _ _)] at h2 ⊢
  obtain ⟨h3, h4⟩ := pow_eq_inv_pow_mul_sq_of_add_two K L.alg hm h2
  have hi := left_ne_zero_of_mul (left_ne_zero_of_mul (K.ne_zero _ _ h3))
  have p3 := L.alg.ne_zero _ _ h3
  have p1 := L.alg.ne_zero _ _ hY
  refine ⟨hasDerivAt_scaled_linear_ratio_powers_eq_zero K L.alg _ h1 h3 hY, ⟨hv, rfl⟩, fun E hE hx => ?_, ⟨hY, ⟨hn, hl⟩, hp⟩, _,
    hasStrictDerivAt_linear_div_linear _ _ hv, mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [AssignmentsAgreeExceptAt] at hE
    simp only [hE, hx, ne_eq, String.reduceEq, not_false_eq_true, and_true]
    exact ⟨⟨hb, h1⟩, ⟨⟨hd, h3⟩, hv, hY⟩, ⟨⟨hi, h0⟩, p3⟩, p1⟩
  · rw [h4]
    dsimp only
    generalize P.pow (env "A" + _) (env "p") = T
    generalize P.pow (env "i" * _ * _) (env "m") = X at p3 ⊢
    generalize P.pow (_ * (env "c" + env "d" * v)⁻¹) (env "m") = Y at p1 ⊢
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    field_simp

theorem rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex : rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponentsWithHeads rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)
    (fun _ h => h) (fun env => evalWithPowers_undefinedOnBranchCutsOf _ _) fun env _ v h => by
      obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      refine ⟨h1, .inl ?_⟩
      simpa [evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_neg_one] using (h2 _ (List.mem_singleton_self _)).2⟩⟩

/-- Rubi 4.17.3.0, 3.2.2 #6: where `F` has a value, `(u/v) ^ m` must have one too, for `u = a + b x` and
`v = c + d x`. -/
theorem rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F : Expr} (hcs : ∀ c ∈ rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.conditions, c ∈ cs)
    (hF : ∀ env : String → 𝕜, evalWithPowers I P env F = evalWithPowers I P env rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.body)
    (hy : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ v : 𝕜,
      DefinedWithPowers I P (Function.update env "x" v) F → DefinedWithPowers I P (Function.update env "x" v) rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.body ∧
        P.powDefined ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "m")) :
    SubstitutionHoldsForAllExponents I P rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.x cs F rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.result rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.integrals rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.substs := by
  have K := L.pow
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  replace hy := hy env hc
  replace hc := fun c h => (L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (hc c (hcs c h))
  simp only [hF]
  suffices H : ∃ κ y : 𝕜 → 𝕜, ∀ v : 𝕜, P.powDefined ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "m") →
      DefinedWithPowers I P (Function.update env "x" v) rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.body → _ from
    let ⟨κ, y, h⟩ := H; ⟨κ, y, fun v hv => h v (hy v hv).2 (hy v hv).1⟩
  simp [rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, TermIsDefined, exprValue, ConditionHolds] at hc
  simp only [rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff]
  simp [TermIsDefined, exprValue, Expr.closed]
  obtain ⟨hs, ⟨j, hn⟩, h0, hq, hr, hm, hb, hd⟩ := hc
  simp only [mul_pow_mul_pow_eq_ratio_pow_int K hn hs]
  refine ⟨fun v => env "d" ^ 2 * P.pow (env "g" * (env "a" + env "b" * v) * (env "b")⁻¹) (env "m") *
      ((P.pow ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) (env "m"))⁻¹ *
        ((P.pow (env "i" * (env "c" + env "d" * v) * (env "d")⁻¹) (env "m"))⁻¹ *
          ((env "b" * env "c" + -(env "a" * env "d"))⁻¹ * (env "i" ^ 2)⁻¹))),
    fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹, fun v hY h1 h2 hu₁ hv₁ hl hp => ?_⟩
  have hv := K.ne_zero _ _ hv₁
  have hn := hn ▸ K.int_defined _ j (mul_ne_zero (K.ne_zero _ _ hu₁) (inv_ne_zero hv))
  rw [(linear_eq_const_mul_linear_of_proportional v hb hq).trans (mul_right_comm _ _ _)] at h1 ⊢
  rw [(linear_eq_const_mul_linear_of_proportional v hd hr).trans (mul_right_comm _ _ _)] at h2 ⊢
  obtain ⟨h3, h4⟩ := pow_eq_inv_pow_mul_sq_of_add_two K L.alg hm h2
  have hi := left_ne_zero_of_mul (left_ne_zero_of_mul (K.ne_zero _ _ h3))
  have p3 := L.alg.ne_zero _ _ h3
  have p1 := L.alg.ne_zero _ _ hY
  refine ⟨hasDerivAt_scaled_linear_ratio_powers_eq_zero K L.alg _ h1 h3 hY, ⟨hv, rfl⟩, fun E hE hx => ?_, ⟨hY, ⟨hn, hl⟩, hp⟩, _,
    hasStrictDerivAt_linear_div_linear _ _ hv, mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  · simp only [AssignmentsAgreeExceptAt] at hE
    simp only [hE, hx, ne_eq, String.reduceEq, not_false_eq_true, and_true]
    exact ⟨⟨hb, h1⟩, ⟨⟨hd, h3⟩, hv, hY⟩, ⟨⟨hi, h0⟩, p3⟩, p1⟩
  · rw [h4]
    dsimp only
    generalize P.pow (env "A" + _) (env "p") = T
    generalize P.pow (env "i" * _ * _) (env "m") = X at p3 ⊢
    generalize P.pow (_ * (env "c" + env "d" * v)⁻¹) (env "m") = Y at p1 ⊢
    generalize env "b" * env "c" + -(env "a" * env "d") = D at h0 ⊢
    generalize env "c" + env "d" * v = V at hv ⊢
    field_simp

theorem rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_complex : rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.HoldsForAllExponentsWithHeads rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.heads], fun E _ => ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      simp [rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_neg_one] at hcs hF ⊢
      have hv := hF.2.1.1.2.mono fun v h => (PowerDerivativeLaws.complexWithHeads E).ne_zero _ _ h
      exact ⟨hv.mono fun _ h => .inl h, (HasNonzeroDerivativeNear.var t).ratio hcs.2.2.1 hv⟩, rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E)
    (fun _ h => h) (fun env => evalWithPowers_undefinedOnBranchCutsOf _ _) fun env _ v h => by
      obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      refine ⟨h1, .inl ?_⟩
      simpa [evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_neg_one] using (h2 _ (List.mem_singleton_self _)).2⟩⟩

/-- `(u/v) ^ m` has a value over ℝ, for `f + g x = g u/b` and `h + i x = i v/d` with powers `m` and `-2 - m`. -/
theorem Section03_02_02.real_powDefined_linear_ratio (E : HeadInterpretation ℝ) {a b c d f g h i m q v : ℝ} (hq : b * f + -(a * g) = 0)
    (hr : d * h + -(c * i) = 0) (hm : m + q + 2 = 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hc : (∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? m = some n) ∨ (FieldInterpretation.real.withHeadInterpretation E).lt 0 (b * d * g * i))
    (h1 : (PowerExtension.realWithHeads E).powDefined (f + g * v) m)
    (h2 : (PowerExtension.realWithHeads E).powDefined (h + i * v) q) :
    (PowerExtension.realWithHeads E).powDefined ((a + b * v) * (c + d * v)⁻¹) m := by
  have K := PowerDerivativeLaws.realWithHeads E
  have h3 := K.ne_zero _ _ h1
  have h4 := K.ne_zero _ _ h2
  rw [linear_eq_const_mul_linear_of_proportional v hb hq] at h3
  rw [linear_eq_const_mul_linear_of_proportional v hd hr] at h4
  have hy := mul_ne_zero (right_ne_zero_of_mul h3) (inv_ne_zero (right_ne_zero_of_mul h4))
  have int (n : ℤ) (hn : m = n) : (PowerExtension.realWithHeads E).powDefined ((a + b * v) * (c + d * v)⁻¹) m :=
    hn ▸ K.int_defined _ n hy
  rcases h1 with h1 | ⟨-, n, hn⟩
  · rcases h2 with h2 | ⟨-, n, hn⟩
    · rcases hc with ⟨n, hn⟩ | hc
      · exact int n ((intValue?_eq_some_iff _ _).1 hn)
      · refine .inl ?_
        have h5 : (a + b * v) * (c + d * v)⁻¹ * (b * d * g * i) =
            (b * d * (c + d * v)⁻¹) ^ 2 * ((f + g * v) * (h + i * v)) := by
          have h6 := right_ne_zero_of_mul h4
          rw [linear_eq_const_mul_linear_of_proportional v hb hq, linear_eq_const_mul_linear_of_proportional v hd hr]
          field_simp
        have h7 : 0 < (b * d * (c + d * v)⁻¹) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hb hd) (inv_ne_zero (right_ne_zero_of_mul h4)))
        exact pos_of_mul_pos_left (h5 ▸ mul_pos h7 (mul_pos h1 h2)) (le_of_lt hc)
    · exact int (-n - 2) (by push_cast; linear_combination hm - hn)
  · exact int n hn

/-- Over ℝ, `(u/v) ^ m` has a value for `m ∈ ℤ` or `b d g i > 0`. -/
theorem rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real : rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.HoldsForAllExponentsWithHeads rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.heads], fun E _ => rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)
    (fun _ h => List.mem_append_left _ h) (fun _ => rfl) fun env hc v h => ⟨h, by
      have K := PowerDerivativeLaws.realWithHeads E
      simp [rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate, rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one] at hc h
      obtain ⟨-, hq, hr, hm, hb, hd, hc⟩ := hc
      exact Section03_02_02.real_powDefined_linear_ratio E hq hr hm hb hd hc h.1.1 h.1.2⟩⟩

/-- Over ℝ, `(u/v) ^ m` has a value for `m ∈ ℤ` or `b d g i > 0`. -/
theorem rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate_holds_real : rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.HoldsForAllExponentsWithHeads rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.heads], fun E _ => rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E)
    (fun _ h => List.mem_append_left _ h) (fun _ => rfl) fun env hc v h => ⟨h, by
      have K := PowerDerivativeLaws.realWithHeads E
      simp [rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one] at hc h
      obtain ⟨-, -, -, hq, hr, hm, hb, hd, hc⟩ := hc
      exact Section03_02_02.real_powDefined_linear_ratio E hq hr hm hb hd hc h.1.1 h.1.2⟩⟩

end OSR.Rubi
