module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_07_08.StatedRules001To052
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Substituting the argument of a logarithm without trig-order tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def logPowerArgument : Expr := .app2 .mul (.var "c") (.pow (.var "x") (.var "n"))

private def trigLogPower (op : UnaryOperation) (v : Expr) : Expr :=
  .pow (.app1 op (.app2 .mul (.var "d") (.app2 .add (.var "a")
    (.app2 .mul (.var "b") (.app1 .ln v))))) (.var "p")

private theorem real_trig_log_substitution (op : UnaryOperation) :
    SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
      [.ne (.var "n") (.int 0)] (trigLogPower op logPowerArgument)
      (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n")
        (.pow logPowerArgument (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
      [("I1", .app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))
        (.app2 .mul (.int (-1)) (.int 1)))) (trigLogPower op (.var "x")))] [("I1", logPowerArgument)] := by
  have H : SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
      [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)] (trigLogPower op logPowerArgument)
      (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "n")
        (.pow logPowerArgument (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))) (.int (-1)))) (.var "I1"))
      [("I1", .app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))
        (.app2 .mul (.int (-1)) (.int 1)))) (trigLogPower op (.var "x")))] [("I1", logPowerArgument)] := by
    unfold trigLogPower logPowerArgument
    refine LogarithmicWeightSubstitution.power PowerDerivativeLaws.real LogarithmPower.real
      PowerAlgebraLaws.real (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n")
      (by decide) (by decide) (by decide) (by decide) (by decide) (fun env hc => ?_)
      (fun _ h => h) (by cases op <;> decide) fun _ _ hv hl =>
      .pow (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
        (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)
    refine ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") PowerDerivativeLaws.real
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (by simp)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (by simp))) (by decide) (by decide)⟩
  intro env hc x hF
  have hlog := (definedWithPowers_of_occurs rfl (trigLogPower op logPowerArgument)
    (show (Expr.app1 .ln logPowerArgument).occurs (trigLogPower op logPowerArgument) = true by cases op <;> decide)).1
    hF.self_of_nhds
  have hc0 : env "c" ≠ 0 := by
    intro h
    have h' := hlog.2
    simp [logPowerArgument, evalWithPowers, Function.update, h, FieldInterpretation.real] at h'
  exact H env (List.forall_mem_cons.2 ⟨by simpa [ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers] using hc0, hc⟩) x hF

/-- At `x = 1/2` the common log argument is 1 and all six trig bases are nonzero.
Only the order-zero test in the original selection rejects this sample. -/
def trigLogSubstitutionSample : String → ℝ
  | "c" => 2
  | "p" => 0
  | "a" => 1/2
  | _ => 1

/-- The substitution requires only a nonzero exponent of the log argument. -/
def rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionWithoutSelection : CalculusRule := { rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitution with
  id := "integration.rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionWithoutSelection"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:9"
  conditions := [.ne (.var "n") (.int 0)] }

theorem rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionWithoutSelection_holds_real : rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionWithoutSelection.HoldsForAllExponents .real :=
  real_trig_log_substitution .sin

theorem rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionWithoutSelection_instance :
    (∀ c ∈ rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionWithoutSelection.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real trigLogSubstitutionSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update trigLogSubstitutionSample "x" (1 / 2)) rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionWithoutSelection.body ∧
    ¬ (∀ c ∈ rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitution.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real trigLogSubstitutionSample c) := by
  refine ⟨by norm_num [rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionWithoutSelection, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, trigLogSubstitutionSample], ?_, ?_⟩
  · have hs := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1/2) (by linarith [Real.pi_gt_three])
    have hc := Real.cos_pos_of_mem_Ioo (show (1/2 : ℝ) ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> linarith [Real.pi_gt_three])
    norm_num [rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionWithoutSelection, rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitution, trigLogSubstitutionSample,
      DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real,
      Real.tan_eq_sin_div_cos, hs.ne', hc.ne']
    exact Or.inl hs
  · intro h
    have hp := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitution])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, trigLogSubstitutionSample] at hp

/-- The substitution requires only a nonzero exponent of the log argument. -/
def rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionWithoutSelection : CalculusRule := { rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitution with
  id := "integration.rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionWithoutSelection"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:10"
  conditions := [.ne (.var "n") (.int 0)] }

theorem rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionWithoutSelection_holds_real : rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionWithoutSelection.HoldsForAllExponents .real :=
  real_trig_log_substitution .cos

theorem rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionWithoutSelection_instance :
    (∀ c ∈ rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionWithoutSelection.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real trigLogSubstitutionSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update trigLogSubstitutionSample "x" (1 / 2)) rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionWithoutSelection.body ∧
    ¬ (∀ c ∈ rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitution.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real trigLogSubstitutionSample c) := by
  refine ⟨by norm_num [rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionWithoutSelection, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, trigLogSubstitutionSample], ?_, ?_⟩
  · have hs := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1/2) (by linarith [Real.pi_gt_three])
    have hc := Real.cos_pos_of_mem_Ioo (show (1/2 : ℝ) ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> linarith [Real.pi_gt_three])
    norm_num [rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionWithoutSelection, rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitution, trigLogSubstitutionSample,
      DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real,
      Real.tan_eq_sin_div_cos, hs.ne', hc.ne']
    exact Or.inl hc
  · intro h
    have hp := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitution])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, trigLogSubstitutionSample] at hp

/-- The substitution requires only a nonzero exponent of the log argument. -/
def rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionWithoutSelection : CalculusRule := { rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitution with
  id := "integration.rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionWithoutSelection"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:27"
  conditions := [.ne (.var "n") (.int 0)] }

theorem rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionWithoutSelection_holds_real : rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionWithoutSelection.HoldsForAllExponents .real :=
  real_trig_log_substitution .tan

theorem rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionWithoutSelection_instance :
    (∀ c ∈ rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionWithoutSelection.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real trigLogSubstitutionSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update trigLogSubstitutionSample "x" (1 / 2)) rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionWithoutSelection.body ∧
    ¬ (∀ c ∈ rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitution.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real trigLogSubstitutionSample c) := by
  refine ⟨by norm_num [rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionWithoutSelection, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, trigLogSubstitutionSample], ?_, ?_⟩
  · have hs := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1/2) (by linarith [Real.pi_gt_three])
    have hc := Real.cos_pos_of_mem_Ioo (show (1/2 : ℝ) ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> linarith [Real.pi_gt_three])
    norm_num [rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionWithoutSelection, rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitution, trigLogSubstitutionSample,
      DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real,
      Real.tan_eq_sin_div_cos, hs.ne', hc.ne']
    exact Or.inl (div_pos hs hc)
  · intro h
    have hp := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitution])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, trigLogSubstitutionSample] at hp

/-- The substitution requires only a nonzero exponent of the log argument. -/
def rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionWithoutSelection : CalculusRule := { rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitution with
  id := "integration.rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionWithoutSelection"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:28"
  conditions := [.ne (.var "n") (.int 0)] }

theorem rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionWithoutSelection_holds_real : rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionWithoutSelection.HoldsForAllExponents .real :=
  real_trig_log_substitution .cot

theorem rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionWithoutSelection_instance :
    (∀ c ∈ rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionWithoutSelection.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real trigLogSubstitutionSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update trigLogSubstitutionSample "x" (1 / 2)) rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionWithoutSelection.body ∧
    ¬ (∀ c ∈ rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitution.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real trigLogSubstitutionSample c) := by
  refine ⟨by norm_num [rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionWithoutSelection, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, trigLogSubstitutionSample], ?_, ?_⟩
  · have hs := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1/2) (by linarith [Real.pi_gt_three])
    have hc := Real.cos_pos_of_mem_Ioo (show (1/2 : ℝ) ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> linarith [Real.pi_gt_three])
    norm_num [rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionWithoutSelection, rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitution, trigLogSubstitutionSample,
      DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real,
      Real.tan_eq_sin_div_cos, hs.ne', hc.ne']
    exact Or.inl (by rw [Real.cot_eq_cos_div_sin]; exact div_pos hc hs)
  · intro h
    have hp := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitution])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, trigLogSubstitutionSample] at hp

/-- The substitution requires only a nonzero exponent of the log argument. -/
def rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionWithoutSelection : CalculusRule := { rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitution with
  id := "integration.rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionWithoutSelection"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:37"
  conditions := [.ne (.var "n") (.int 0)] }

theorem rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionWithoutSelection_holds_real : rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionWithoutSelection.HoldsForAllExponents .real :=
  real_trig_log_substitution .sec

theorem rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionWithoutSelection_instance :
    (∀ c ∈ rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionWithoutSelection.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real trigLogSubstitutionSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update trigLogSubstitutionSample "x" (1 / 2)) rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionWithoutSelection.body ∧
    ¬ (∀ c ∈ rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitution.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real trigLogSubstitutionSample c) := by
  refine ⟨by norm_num [rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionWithoutSelection, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, trigLogSubstitutionSample], ?_, ?_⟩
  · have hs := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1/2) (by linarith [Real.pi_gt_three])
    have hc := Real.cos_pos_of_mem_Ioo (show (1/2 : ℝ) ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> linarith [Real.pi_gt_three])
    norm_num [rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionWithoutSelection, rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitution, trigLogSubstitutionSample,
      DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real,
      Real.tan_eq_sin_div_cos, hs.ne', hc.ne']
    exact Or.inl (by simpa [RealFunctions.sec, one_div] using inv_pos.mpr hc)
  · intro h
    have hp := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitution])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, trigLogSubstitutionSample] at hp

/-- The substitution requires only a nonzero exponent of the log argument. -/
def rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionWithoutSelection : CalculusRule := { rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitution with
  id := "integration.rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionWithoutSelection"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.8 u trig(a+b log(c x^n))^p:38"
  conditions := [.ne (.var "n") (.int 0)] }

theorem rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionWithoutSelection_holds_real : rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionWithoutSelection.HoldsForAllExponents .real :=
  real_trig_log_substitution .csc

theorem rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionWithoutSelection_instance :
    (∀ c ∈ rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionWithoutSelection.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real trigLogSubstitutionSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update trigLogSubstitutionSample "x" (1 / 2)) rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionWithoutSelection.body ∧
    ¬ (∀ c ∈ rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitution.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real trigLogSubstitutionSample c) := by
  refine ⟨by norm_num [rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionWithoutSelection, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, trigLogSubstitutionSample], ?_, ?_⟩
  · have hs := Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1/2) (by linarith [Real.pi_gt_three])
    have hc := Real.cos_pos_of_mem_Ioo (show (1/2 : ℝ) ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) by
      constructor <;> linarith [Real.pi_gt_three])
    norm_num [rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionWithoutSelection, rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitution, trigLogSubstitutionSample,
      DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real,
      Real.tan_eq_sin_div_cos, hs.ne', hc.ne']
    exact Or.inl (by simpa [RealFunctions.csc, one_div] using inv_pos.mpr hs)
  · intro h
    have hp := h (.ne (.var "p") (.int 0)) (by simp [rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitution])
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, trigLogSubstitutionSample] at hp

end OSR.Rubi
