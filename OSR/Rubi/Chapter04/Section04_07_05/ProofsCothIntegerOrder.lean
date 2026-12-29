module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules017To071AndUnreleasedRules033To065
public import OSR.Toolkit.TrigSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigExcluded
import OSR.Toolkit.TrigUnknown

@[expose] public section
noncomputable section

/-! # The real coth substitution at any integer order -/

namespace OSR.Rubi


section

open OSR OSR.Calculus OSR.FractionalPower

open OSR.Toolkit

section

variable (H : HeadInterpretation ℝ)

local notation "I" => (FieldInterpretation.real.withHeadInterpretation H)
local notation "P" => (PowerExtension.realWithHeads H)

private theorem real_sinh_ratio_step
    {env : String → ℝ} {x m N : String} {φ δe κe R p : Expr} {o₂ : UnaryOperation}
    {a k δ κ : ℝ}
    (fr : TrigSubstitutionFrame I P env x N φ δe κe a k δ κ)
    {n : ℤ}
    (h₁ : m ≠ x) (hn : env m = n)
    (hG : ∀ E e, evalWithPowers I P E (.app1 o₂ e) = Real.cosh (evalWithPowers I P E e) * (Real.sinh (evalWithPowers I P E e))⁻¹)
    (hR : ∀ E, AssignmentsAgreeExceptAt env E x N → DefinedWithPowers I P E R ∧ evalWithPowers I P E R = 1 + 1 * (δ * E x) ^ 2)
    (hp : ConstantValue I P env x N p ((n - 1) / 2 : ℝ)) (hκ : κ * 1 * k = δ * (δ ^ n)⁻¹) :
    TrigIntegrandSubstitutionStep I P env x φ .sinh Real.sinh a k δ κ (.pow (.app1 o₂ φ) (.var m))
      (.app2 .mul (.pow R p) (.pow (.pow (.var x) (.var m)) (.int (-1)))) := fun v _ hW => by
  let K := PowerDerivativeLaws.realWithHeads H
  let S := HasCofactorDerivative.sinh (TrigAndExpLaws.realWithHeads H)
  let C := Real.cosh
  let T := Real.sinh
  obtain ⟨hg, eW⟩ := fr.evalWithPowers_trig_pow_integer_parameter K (G := fun u => C u * (T u)⁻¹) h₁ hn hG hW
  have hc := left_ne_zero_of_mul hg
  have ht : T (a + k * v) ≠ 0 := fun h => right_ne_zero_of_mul hg (by rw [h, inv_zero])
  obtain ⟨r, e⟩ := hR _ (.update (T (a + k * v) * δ⁻¹))
  rw [(fr.assignments_agree_and_scaled_variable_eq (w := 0)).2, one_mul, add_comm 1, ← Real.cosh_sq] at e
  obtain ⟨dp, ep⟩ := hp _ (.update (T (a + k * v) * δ⁻¹))
  obtain ⟨dy, ey⟩ := fr.evalWithPowers_variable_pow_integer_parameter K h₁ hn ht
  have hδ := fr.δ_ne
  have hδn := zpow_ne_zero n hδ
  have htn := zpow_ne_zero n ht
  refine ⟨_, S.deriv _, S.isOpenMapAt_of_cofactor_ne_zero hc, ⟨⟨r, dp, .inr ?_⟩, dy, trivial, .inl ⟨rfl, -1,
    by simp [evalWithPowers], fun _ => ?_⟩⟩, ?_⟩
  · rw [e, ep]
    exact Or.inl (sq_pos_of_pos (Real.cosh_pos _))
  · rw [ey]
    exact mul_ne_zero htn (inv_ne_zero hδn)
  · have hcn : C (a + k * v) ^ n = (C (a + k * v) ^ (2 : ℕ)) ^ ((n - 1) / 2 : ℝ) * C (a + k * v) := by
      have hp := Real.cosh_pos (a+k*v)
      change (Real.cosh (a+k*v)) ^ n = ((Real.cosh (a+k*v)) ^ (2 : ℕ)) ^ ((n-1)/2 : ℝ) * Real.cosh (a+k*v)
      rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_add_one hp.ne']
      congr 1
      ring
    rw [eW, show evalWithPowers I P _ (.app2 .mul (.pow R p) (.pow _ (.int (-1)))) =
      (P).pow (evalWithPowers I P _ R) (evalWithPowers I P _ p) * (P).pow (evalWithPowers I P _ _) ((-1 : ℤ) : ℝ) from rfl, e, ep,
      ey, mul_zpow, hcn, inv_zpow]
    simp only [Int.cast_neg, Int.cast_one, K.pow_neg_one, one_mul]
    change (C (a+k*v) ^ (2 : ℕ)) ^ ((n-1)/2 : ℝ) * C (a+k*v) * (T (a+k*v) ^ n)⁻¹ =
      κ * ((C (a+k*v) ^ (2 : ℕ)) ^ ((n-1)/2 : ℝ) * (T (a+k*v) ^ n * (δ ^ n)⁻¹)⁻¹ *
        (C (a+k*v) * (k * δ⁻¹)))
    have hEq : κ * k * δ ^ n = δ := by field_simp at hκ; exact hκ
    rw [mul_inv, inv_inv]
    calc
      _ = ((C (a+k*v) ^ (2 : ℕ)) ^ ((n-1)/2 : ℝ) * C (a+k*v) * (T (a+k*v) ^ n)⁻¹) * δ * δ⁻¹ := by
        rw [mul_assoc _ δ, mul_inv_cancel₀ hδ, mul_one]
      _ = _ := by nth_rw 1 [← hEq]; ring


end

/-- The positive real cosh square allows both parities in the coth substitution. -/
def rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder : CalculusRule := { rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitution with
  id := "integration.rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:53"
  conditions := [.int (.var "n"),
    .ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder.heads : List HeadSemantics := []

private theorem rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder_holds_with_heads (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder.x rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder.conditions rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder.body rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder.result
      rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder.integrals rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder.substs := by
  let K := PowerDerivativeLaws.realWithHeads E
  let A := TrigAndExpLaws.realWithHeads E
  refine substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) ?_
  intro env hc
  obtain ⟨j, hn⟩ : ∃ j : ℤ, env "n" = j := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.imp
    fun _ => ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).1
  have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 1) rfl)).1
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
    decide⟩ hc0 hb0 hδ s (.mul (.int 1) (.inv K (.mul (.mul (.var (m := "b") (by decide) (by
    decide)) (.var (m := "c") (by decide) (by decide))) (.pow_pred K s hδ (by decide) (by decide)
    hn)) (mul_ne_zero (mul_ne_zero hb0 hc0) (zpow_ne_zero _ hδ))))
  exact ⟨_, _, _, _, fr, real_sinh_ratio_step E fr (by decide) hn (fun _ _ => A.coth_eq _) (s.quadratic K (by simp)) (fun F hF => by
      simp only [DefinedWithPowers, evalWithPowers, hF "n" (by decide) (by decide), Int.cast_neg, Int.cast_one,
        Int.cast_ofNat, K.pow_neg_one, hn]
      refine ⟨by norm_num, by ring⟩) (by
        have hδn := zpow_ne_zero j hδ
        rw [zpow_sub_one₀ hδ]
        push_cast
        field_simp)
    ⟩

theorem rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder.heads rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder.heads], fun E _ =>
    rubi04_07_05Rule055FunctionOfSinhTimesCothPowerSubstitutionAtAnyIntegerOrder_holds_with_heads E⟩

end

end OSR.Rubi
