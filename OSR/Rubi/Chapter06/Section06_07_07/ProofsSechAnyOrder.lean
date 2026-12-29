module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules021To022
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Real sech powers at arbitrary orders

`∫ F^(c (a + b x)) sech(d + e x)^n dx` over ℝ, `n` arbitrary: `z = -e^(2 (d + e x))` is negative and
`sech u = 2 e^u/(1 - z)`.  -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The positive real sech base allows arbitrary real order. -/
def rubi06_07_07Rule021ExpTimesSechPowerClosedFormAtAnyRealOrder : CalculusRule := { rubi06_07_07Rule021ExpTimesSechPowerClosedForm with
  id := "integration.rubi06_07_07Rule021ExpTimesSechPowerClosedFormAtAnyRealOrder"
  legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.7 F^(c (a+b x)) hyper(d+e x)^n:19"
  conditions := [.ne (.var "e") (.int 0),
    .or (.nint (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))) (.gt (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.int 0))] }

noncomputable def rubi06_07_07Rule021ExpTimesSechPowerClosedFormAtAnyRealOrder.heads : List HeadSemantics := rubi06_07_07Rule021ExpTimesSechPowerClosedForm.heads

private theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormAtAnyRealOrder_holds_with_heads (E : HeadInterpretation ℝ)
    {F : ℝ → ℝ → ℝ → ℝ → ℝ} {Off : ℝ → Prop}
    (H : Hypergeometric2F1DerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) F Off)
    (off : ∀ u : ℝ, Off (-Real.exp u)) :
    AntiderivativeHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi06_07_07Rule021ExpTimesSechPowerClosedFormAtAnyRealOrder.conditions rubi06_07_07Rule021ExpTimesSechPowerClosedFormAtAnyRealOrder.body rubi06_07_07Rule021ExpTimesSechPowerClosedFormAtAnyRealOrder.result := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let K := PowerDerivativeLaws.realWithHeads E
  let A := PowerAlgebraLaws.real_with_heads E
  let C := TrigAndExpLaws.realWithHeads E
  have pos : ∀ B : ℝ, 0 < B → ¬IsNonpositiveInteger B := fun B hB =>
    not_isNonpositiveInteger_iff.2 fun k hk => by have h := k.cast_nonneg (α := ℝ); linarith
  intro env hcs t hF
  simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormAtAnyRealOrder, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨he, hB⟩ := hcs
  have h20 : (2 : ℝ) ≠ 0 := two_ne_zero
  have lF : I.lnDefined Fb := by tauto
  have hB' : ¬IsNonpositiveInteger (n * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) :=
    hB.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast
      fun k hk => h.2 k ((I.toInt?_eq _ _).2 hk)) fun h => pos _ h.2
  have e1 : e * n + b * c * I.ln Fb = (n * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) * (2 * e) := by
    field_simp
  have hD : e * n + b * c * I.ln Fb ≠ 0 := by
    rw [e1]
    exact mul_ne_zero (fun h => hB' ⟨0, by rw [h]; simp⟩) (mul_ne_zero h20 he)
  obtain ⟨hF1, hF2, -⟩ := hF
  refine ⟨⟨⟨⟨Or.inl (show (0 : ℝ) < 2 by norm_num), hF1⟩, lF, .inl hD⟩, ⟨lF, .inl he⟩,
    .of_forall fun v => .inl ⟨by ring, hB', .inl (off _)⟩⟩, ?_⟩
  have hl : HasDerivAt (fun v => d + e * v) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  have d1 := (C.exp (n * (d + e * t))).comp t (hl.const_mul n)
  have d2 := (C.exp (2 * (d + e * t))).comp t (hl.const_mul (2 : ℝ))
  have d3 := (A.const_base Fb (c * (a + b * t)) lF).comp t
    ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul c)
  have h := (H.hasDerivAt_factor_mul (a := n) (p := -n) (ρ := 2 * e)
    (c := 1 + n * 2⁻¹ + b * c * I.ln Fb * (e⁻¹ * 2⁻¹))
    (y := fun v => I.exp (n * (d + e * v)) * P.pow Fb (c * (a + b * v)))
    (z := fun v => -I.exp (2 * (d + e * v))) hB' (by ring) rfl (off _)
    ((d1.fun_mul d3).congr_deriv (by
      simp only [Function.comp]
      linear_combination I.exp (n * (d + e * t)) * P.pow Fb (c * (a + b * t)) * e1))
    (d2.fun_neg.congr_deriv (by ring))).const_mul
      (P.pow 2 n * (e * n + b * c * I.ln Fb)⁻¹)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have e3 : I.exp (2 * (d + e * t)) = I.exp (d + e * t) ^ 2 := by rw [two_mul, C.exp_add, sq]
  rw [sub_neg_eq_add, C.sech_eq, C.cosh_exp, e3, ← e1]
  let U := d + e * t
  let y := Real.exp U
  let W := (Fb : ℝ) ^ (c * (a + b*t))
  let D := e * n + b * c * Real.log Fb
  have hy : 0 < y := Real.exp_pos _
  have hq : 0 < 1 + y ^ 2 := by positivity
  change D ≠ 0 at hD
  change (2 : ℝ) ^ n * D⁻¹ * (D * (Real.exp (n * U) * W) * (1 + y ^ 2) ^ (-n)) =
    W * (((y + y⁻¹) * (2 : ℝ)⁻¹)⁻¹) ^ n
  have hsech : ((y + y⁻¹) * (2 : ℝ)⁻¹)⁻¹ = 2 * y * (1 + y ^ 2)⁻¹ := by
    field_simp [hy.ne', hq.ne']
    <;> ring
  rw [hsech, Real.mul_rpow (by positivity) (inv_nonneg.mpr hq.le),
    Real.mul_rpow (by norm_num) hy.le, Real.inv_rpow hq.le, ← Real.rpow_neg hq.le, mul_comm n U, Real.exp_mul]
  field_simp [hD] <;> ring

theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormAtAnyRealOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_07Rule021ExpTimesSechPowerClosedFormAtAnyRealOrder.heads rubi06_07_07Rule021ExpTimesSechPowerClosedFormAtAnyRealOrder .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi06_07_07Rule021ExpTimesSechPowerClosedFormAtAnyRealOrder_holds_with_heads E
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormAtAnyRealOrder.heads, rubi06_07_07Rule021ExpTimesSechPowerClosedForm.heads]) hE)
    (fun u => (neg_lt_zero.2 (Real.exp_pos u)).trans one_pos)⟩

end

end OSR.Rubi
