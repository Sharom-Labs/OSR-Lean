module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules017To071AndUnreleasedRules033To065
public import OSR.Toolkit.TrigSubstitution
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules012To083AndUnreleasedRule072
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigExcluded
import OSR.Toolkit.TrigUnknown

@[expose] public section
noncomputable section

/-! # Reciprocal trigonometric substitutions allow order zero -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower

/-- The reciprocal substitution uses no nonzero test on the exponent. -/
def rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero : CalculusRule := { rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitution with
  id := "integration.rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:29"
  conditions := [.int (.var "n"),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero.heads : List HeadSemantics := []

private theorem rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero.x rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero.conditions rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero.body rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero.result
      rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero.integrals rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, env "n" = n := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun _
      => (I.toInt?_eq _ _).1
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_trig_neg_pow K (.tan A) (by decide) hn (fun _ _ h => h.2) (fun _ _
      => A.cot_eq_tan_inv _) (s.quadratic K (by simp)) (by
          have hδn := zpow_ne_zero n hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero.heads rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero.heads], fun E _ =>
    rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero.heads rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero.heads], fun E _ =>
    rubi04_07_05Rule029FunctionOfTanTimesCotPowerSubstitutionIncludingOrderZero_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

/-- The reciprocal substitution uses no nonzero test on the exponent. -/
def rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero : CalculusRule := { rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitution with
  id := "integration.rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:30"
  conditions := [.int (.var "n"),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero.heads : List HeadSemantics := []

private theorem rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero.x rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero.conditions rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero.body rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero.result
      rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero.integrals rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, env "n" = n := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun _
      => (I.toInt?_eq _ _).1
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int (-1)) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_trig_neg_pow K (.cot A) (by decide) hn (fun _ _ h => h.2) (fun _ _
      => A.tan_eq_cot_inv _) (s.quadratic K (by simp)) (by
          have hδn := zpow_ne_zero n hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero.heads rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero.heads], fun E _ =>
    rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero.heads rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero.heads], fun E _ =>
    rubi04_07_05Rule030FunctionOfCotTimesTanPowerSubstitutionIncludingOrderZero_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

/-- The reciprocal substitution uses no nonzero test on the exponent. -/
def rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero : CalculusRule := { rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitution with
  id := "integration.rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:31"
  conditions := [.int (.var "n"),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero.heads : List HeadSemantics := []

private theorem rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero.x rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero.conditions rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero.body rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero.result
      rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero.integrals rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, env "n" = n := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun _
      => (I.toInt?_eq _ _).1
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_trig_neg_pow K (.tanh A) (by decide) hn (fun _ _ h => h.2) (fun _
      _ => A.coth_eq_tanh_inv _) (s.evalWithPowers_sub_sq_scaled_variable K (by simp)) (by
          have hδn := zpow_ne_zero n hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero.heads rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero.heads], fun E _ =>
    rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero.heads rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero.heads], fun E _ =>
    rubi04_07_05Rule031FunctionOfTanhTimesCothPowerSubstitutionIncludingOrderZero_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩

/-- The reciprocal substitution uses no nonzero test on the exponent. -/
def rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero : CalculusRule := { rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitution with
  id := "integration.rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:32"
  conditions := [.int (.var "n"),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero.heads : List HeadSemantics := []

private theorem rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero.x rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero.conditions rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero.body rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero.result
      rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero.integrals rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero.substs :=
  substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) fun env hc => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, env "n" = n := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp fun _
      => (I.toInt?_eq _ _).1
    have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
      decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
      hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
    exact ⟨_, _, _, _, fr, fr.step_trig_neg_pow K (.coth A) (by decide) hn (fun _ _ h => h.2) (fun _
      _ => A.tanh_eq_coth_inv _) (s.evalWithPowers_sub_sq_scaled_variable K (by simp)) (by
          have hδn := zpow_ne_zero n hδ
          rw [zpow_sub_one₀ hδ]
          push_cast
          field_simp)
      ⟩

theorem rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero.heads rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero.heads], fun E _ =>
    rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero.heads rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero.heads], fun E _ =>
    rubi04_07_05Rule032FunctionOfCothTimesTanhPowerSubstitutionIncludingOrderZero_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)⟩


end

end OSR.Rubi
