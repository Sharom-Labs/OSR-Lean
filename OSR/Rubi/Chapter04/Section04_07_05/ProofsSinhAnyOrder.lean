module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules017To071AndUnreleasedRules033To065
import OSR.FractionalPower.WithExt
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigUnknown

@[expose] public section
noncomputable section

/-! # Substitution by real sinh at any order

The cofactor `cosh` and its reciprocal are positive, so the quadratic
power in the new variable need not be integral.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem real_sinh_cofactor {E : HeadInterpretation ℝ}
    {env : String → ℝ} {x N : String} {φ δe κe R p : Expr} {a k δ κ q : ℝ}
    {G : ℝ → ℝ} {o₂ : UnaryOperation}
    (fr : TrigSubstitutionFrame (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      env x N φ δe κe a k δ κ)
    (hG : ∀ v, evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update env x v) (.app1 o₂ φ) = G (a + k*v))
    (hR : ∀ F, AssignmentsAgreeExceptAt env F x N →
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) F R ∧
        evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) F R =
          1 + (δ * F x)^2)
    (hp : ConstantValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env x N p q)
    (hx : "n" ≠ x) (hκ : κ * k = δ)
    (hpow : ∀ u, G u ^ env "n" = ((Real.cosh u)^ (2 : ℕ)) ^ q * Real.cosh u) :
    TrigIntegrandSubstitutionStep (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      env x φ .sinh Real.sinh a k δ κ (.pow (.app1 o₂ φ) (.var "n")) (.pow R p) := by
  intro v _ _
  let u := a + k*v
  let y := Real.sinh u * δ⁻¹
  have hδ := fr.δ_ne
  have hpos := Real.cosh_pos u
  obtain ⟨dr, er⟩ := hR _ (.update y)
  obtain ⟨dp, ep⟩ := hp _ (.update y)
  rw [Function.update_self, show δ * y = Real.sinh u by dsimp [y]; field_simp,
    add_comm 1, ← Real.cosh_sq u] at er
  refine ⟨_, Real.hasStrictDerivAt_sinh u, IsOpenMapAt.of_deriv (Real.hasStrictDerivAt_sinh u) hpos.ne',
    ⟨dr, dp, .inr ?_⟩, ?_⟩
  · rw [er, ep]
    exact Or.inl (sq_pos_of_pos hpos)
  · change (evalWithPowers _ _ _ (.app1 o₂ φ)) ^ (Function.update env x v "n") =
      κ * ((evalWithPowers _ _ _ R) ^ (evalWithPowers _ _ _ p) * (Real.cosh u * (k * δ⁻¹)))
    rw [hG, Function.update_of_ne hx, hpow, er, ep]
    field_simp
    linear_combination -((Real.cosh u)^ (2 : ℕ)) ^ q * Real.cosh u * hκ

/-- The real sinh substitution needs no odd-integer order of cosh. -/
def rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder : CalculusRule := { rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution with
  id := "integration.rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:47"
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder.heads : List HeadSemantics := rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution.heads

private theorem rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder_holds_with_heads (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder.x rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder.conditions rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder.body rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder.result
      rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder.integrals rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder.substs := by
  let K := PowerDerivativeLaws.realWithHeads E
  let A := TrigAndExpLaws.realWithHeads E
  refine substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) ?_
  intro env hc
  have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
    decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
    := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
  refine ⟨_, _, _, _, fr, real_sinh_cofactor (x := "x") (G := Real.cosh) (q := (env "n" - 1) / 2) fr ?_ (fun F hF => by simpa only [one_mul] using s.quadratic K (z := 1) (by simp) F hF) ?_ (by decide) (by field_simp) ?_⟩
  · intro v
    rw [show evalWithPowers _ _ _ (.app1 _ _) =
      (FieldInterpretation.real.withHeadInterpretation E).fn _ (evalWithPowers _ _ _ _) from rfl]
    rw [(fr.arg _ (.update v)).2, Function.update_self]
    rfl
  · intro F hF
    simp only [DefinedWithPowers, evalWithPowers, hF "n" (by decide) (by decide), Int.cast_neg, Int.cast_one, Int.cast_ofNat, K.pow_neg_one]
    refine ⟨by norm_num, by ring⟩
  · intro u
    have hu := Real.cosh_pos u
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_add_one (ne_of_gt hu)]
    congr 1
    ring

/-- Correctness of the real sinh substitution without the odd-order selector. -/
theorem rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder.heads rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder.heads, rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitution.heads], fun E _ => rubi04_07_05Rule049FunctionOfSinhTimesCoshPowerSubstitutionAtAnyRealOrder_holds_with_heads E⟩

/-- The real sinh substitution needs no odd-integer order of sech. -/
def rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder : CalculusRule := { rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution with
  id := "integration.rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:48"
  conditions := [.ne (.fn "d" (.args [(.var "c"), (.var "a"), (.var "b")])) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder.heads : List HeadSemantics := rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution.heads

private theorem rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder_holds_with_heads (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder.x rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder.conditions rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder.body rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder.result
      rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder.integrals rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder.substs := by
  let K := PowerDerivativeLaws.realWithHeads E
  let A := TrigAndExpLaws.realWithHeads E
  refine substitutionHoldsForAllExponents_arbitrary_function_mul_changing_factor K (fun _ _ => rfl) (by decide) ?_
  intro env hc
  have hc0 : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hb0 : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hδ := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have s := ConstantValue.function_of_three_parameters (x := "x") (N := "I1") (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  have fr := TrigSubstitutionFrame.of_scaled_linear_argument (a := "a") ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by
    decide⟩ hc0 hb0 hδ s (.mul s (.inv K (.mul (.var (m := "b") (by decide) (by decide)) (.var (m
    := "c") (by decide) (by decide))) (mul_ne_zero hb0 hc0)))
  refine ⟨_, _, _, _, fr, real_sinh_cofactor (x := "x") (G := fun u => (Real.cosh u)⁻¹) (q := (-env "n" - 1) / 2) fr ?_ (fun F hF => by simpa only [one_mul] using s.quadratic K (z := 1) (by simp) F hF) ?_ (by decide) (by field_simp) ?_⟩
  · intro v
    rw [show evalWithPowers _ _ _ (.app1 _ _) =
      (FieldInterpretation.real.withHeadInterpretation E).fn _ (evalWithPowers _ _ _ _) from rfl]
    rw [A.sech_eq]
    rw [(fr.arg _ (.update v)).2, Function.update_self]
    rfl
  · intro F hF
    simp only [DefinedWithPowers, evalWithPowers, hF "n" (by decide) (by decide), Int.cast_neg, Int.cast_one, Int.cast_ofNat, K.pow_neg_one]
    refine ⟨by norm_num, by ring⟩
  · intro u
    have hu := Real.cosh_pos u
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_add_one (ne_of_gt hu)]
    rw [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
    congr 1
    ring

/-- Correctness of the real sinh substitution without the odd-order selector. -/
theorem rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder.heads rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder.heads, rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitution.heads], fun E _ => rubi04_07_05Rule050FunctionOfSinhTimesSechPowerSubstitutionAtAnyRealOrder_holds_with_heads E⟩

end OSR.Rubi
