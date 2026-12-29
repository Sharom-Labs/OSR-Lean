module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules021To022
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.Hypergeometric2F1Exp
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # The terminating csch primitive without exponential-weight selectors

`∫ F^(c (a + b x)) csch(d + e x)^n dx` for an integer `n ≤ 0`: `₂F₁` is a polynomial in
`e^(2 (d + e x))`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- A terminating `₂F₁` is defined on its usual cut too; no nonconstant-weight test is needed. -/
def rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder : CalculusRule := { rubi06_07_07Rule022ExpTimesCschPowerClosedForm with
  id := "integration.rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:20"
  conditions := [.int (.var "n"),
    .ne (.var "e") (.int 0),
    .ge (.int 0) (.var "n"),
    .or (.nint (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))) (.gt (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.int 0))] }

noncomputable def rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder.heads : List HeadSemantics := rubi06_07_07Rule022ExpTimesCschPowerClosedForm.heads

private theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (C : TrigAndExpLaws I)
    (nonpos : ∀ k : ℤ, I.lt (k : 𝕜) 0 ∨ 0 = (k : 𝕜) → k ≤ 0) (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder.conditions rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder.body
        rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder.result := by
  intro env hcs' t hF
  simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder, rubi06_07_07Rule022ExpTimesCschPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one] at hcs' hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n"
      = n at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by assumption
  have hj := nonpos j (by assumption)
  have he : e ≠ 0 := by assumption
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hB : ((I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      ∀ x : ℤ, ¬j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹) = x) ∨
      (I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      I.lt 0 (j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) := by assumption
  have lF : I.lnDefined Fb := hB.elim (fun h => h.1.1) fun h => h.1.1
  have hκ : ¬IsNonpositiveInteger (j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) :=
    hB.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h.2) fun h => H.pos _ h.2
  clear hB
  have e1 : e * j + b * c * I.ln Fb =
      (j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) * (2 * (e)) := by
    field_simp
  have hD : e * j + b * c * I.ln Fb ≠ 0 := by
    rw [e1]
    exact mul_ne_zero (fun h => hκ ⟨0, by rw [h]; simp⟩) (mul_ne_zero h20 he)
  have hw : HasDerivAt (fun v => (d + e * v)) (e) t := by
    simpa using (((hasDerivAt_id' t).const_mul e).const_add (d))
  have h := (H.hasDerivAt_exp_mul_pow_mul_hypergeometric_of_nonpos A C hj (σ := 1) (a := a) (b := b) (c := c)
    (γ := 1 + j * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) hκ (by ring) hw lF e1).const_mul
      (P.pow (-2 : 𝕜) j * (e * j + b * c * I.ln Fb)⁻¹)
  refine ⟨by
    refine ⟨⟨⟨K.int_defined _ _ (neg_ne_zero.2 h20), by assumption⟩, lF, .inl hD⟩, ⟨lF, .inl he⟩,
      .of_forall fun v => .inl ⟨by ring, hκ, .inr (isNonpositiveInteger_of_nonpos hj)⟩⟩, ?_⟩
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have E0 := C.exp_ne ((d + e * t))
    have e3 : I.exp (2 * ((d + e * t))) = I.exp ((d + e * t)) ^ 2 := by rw [two_mul, C.exp_add, sq]
    rw [K.pow_int, K.pow_int, ← Int.cast_neg, K.pow_int, C.csch_eq, C.sinh_exp, e3, ex, ← e1]
    rw [sub_eq_add_neg (I.exp _), inv_half_sub_inv_zpow E0, one_mul]
    field_simp
  · dsimp only
    ring_nf

/-- RUBI 6.7.7 #20 for `n ≤ 0` and `n/2 + b c Log[F]/(2 e)` that is not `0, -1, -2, …`, over ℝ. -/
theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder.heads rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder.heads, rubi06_07_07Rule022ExpTimesCschPowerClosedForm.heads]) hE) (TrigAndExpLaws.realWithHeads E)
    (fun k h => h.elim (fun h => (Int.cast_lt_zero.1 h).le) (fun h => le_of_eq (by exact_mod_cast h.symm))) (fun k u => show Real.exp (k * u) = Real.exp u ^ k by
      rw [mul_comm, Real.exp_mul, Real.rpow_intCast])⟩

/-- RUBI 6.7.7 #20 for `n ≤ 0` and `n/2 + b c Log[F]/(2 e)` that is not `0, -1, -2, …`, over ℂ. -/
theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder.heads rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder .complex :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (PowerAlgebraLaws.complex_with_heads E) (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder.heads,
        rubi06_07_07Rule022ExpTimesCschPowerClosedForm.heads]) hE)
    (TrigAndExpLaws.complexWithHeads E) (fun k h => h.elim (fun h => (Int.cast_lt_zero.1 (show (k : ℝ) < 0 by simpa using h.2.2)).le)
      (fun h => le_of_eq (by exact_mod_cast h.symm)))
    (fun k u => Complex.exp_int_mul u k)⟩

theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder_holds_complex :
    rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder.HoldsForAllExponentsWithHeads rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

/-- The newly admitted order zero has lower parameter `3/2`. -/
theorem rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder_instance_real :
    let env : String → ℝ := fun s => if s = "n" then 0 else if s = "F" then Real.exp 1 else 1
    let r := rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" 0) r.body := by
  have h₁ : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have h₂ : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr (by norm_num)
  norm_num [rubi06_07_07Rule022ExpTimesCschPowerClosedFormAtNonpositiveOrder,
    rubi06_07_07Rule022ExpTimesCschPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    PowerExtension.real, RealFunctions.csch, h₁, h₂.ne', Real.exp_pos,
    intValue?_eq_some_iff]

end

end OSR.Rubi
