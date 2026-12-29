module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRule011
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.CotangentAppell
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # The direct cotangent Appell formula at a terminating first order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The written first Appell argument may cross its cut when the first order terminates. -/
def rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAtTerminatingFirstOrder : CalculusRule :=
  { rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm with
    id := "integration.rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAtTerminatingFirstOrder"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:11"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .ne (.var "e") (.int 0), .ne (.var "d") (.int 0), .ne (.var "a") (.int 0),
      .int (.app2 .add (.var "m") (.var "n")), .ge (.int 0) (.app2 .add (.var "m") (.var "n")),
      .or (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))
        (.gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0))] }

noncomputable def rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAtTerminatingFirstOrder.heads : List HeadSemantics := [Heads.appellF1]

/-- Within the sine range the two affine terms have the same sign as `b/s`,
except at the endpoints, where the defined source cotangent power excludes zeros. -/
private theorem cotangent_appell_second_lt_one {a b s k y : ℝ}
    (hab : a^2 + -b^2 = 0) (a0 : a ≠ 0) (s0 : s ≠ 0) (k0 : k ≠ 0) (hsk : s^2+k^2=1)
    (hy : y = b*s⁻¹) : (a + -y) * (a+y)⁻¹ < 1 := by
  have hsi : 1 < (s ^ 2)⁻¹ := (one_lt_inv₀ (sq_pos_of_ne_zero s0)).2 (by nlinarith [sq_pos_of_ne_zero k0])
  have hya : a^2 < y^2 := by
    rw [hy, mul_pow, inv_pow, show b^2 = a^2 by linarith]
    exact lt_mul_of_one_lt_right (sq_pos_of_ne_zero a0) hsi
  have h1 : 0 < y * (a+y) := by
    by_cases hy' : 0 ≤ y
    · have hp : |a| < y := (sq_lt_sq.1 hya).trans_le (by rw [abs_of_nonneg hy'])
      exact mul_pos ((abs_nonneg a).trans_lt hp) (by linarith [neg_abs_le a])
    · have hp : |a| < -y := by simpa only [abs_of_neg (lt_of_not_ge hy')] using sq_lt_sq.1 hya
      exact mul_pos_of_neg_of_neg (lt_of_not_ge hy') (by linarith [le_abs_self a])
  have hn : a+y ≠ 0 := right_ne_zero_of_mul h1.ne'
  have h2 : 0 < y * (a+y)⁻¹ := by
    rw [← div_eq_mul_inv, div_pos_iff]; exact mul_pos_iff.1 h1
  have eq : 1 - (a + -y) * (a+y)⁻¹ = 2 * (y * (a+y)⁻¹) := by field_simp [hn]; ring
  exact sub_pos.mp (eq ▸ mul_pos two_pos h2)

set_option linter.unusedSimpArgs false in
theorem rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAtTerminatingFirstOrder_holds_real : rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAtTerminatingFirstOrder.HoldsForAllExponentsWithHeads rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAtTerminatingFirstOrder.heads .real := by
  refine ⟨appellF1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  let P := PowerExtension.realWithHeads E
  have K := PowerDerivativeLaws.realWithHeads E
  have A := PowerAlgebraLaws.real_with_heads E
  have C := TrigAndExpLaws.realWithHeads E
  have H := AppellF1DerivativeLaws.real (List.mem_singleton_self _) hE
  simp [rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAtTerminatingFirstOrder, rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨hab, e0, d0, a0, ⟨j, hj⟩, hj₀, hB'⟩ := hcs
  have b0 : b ≠ 0 := by intro h; apply a0; simpa [h] using hab
  have hB : ¬IsNonpositiveInteger ((m + 1) * 2⁻¹) :=
    hB'.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h) fun h => H.pos _ h
  have hm : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  have hjR : (j : ℝ) ≤ 0 := by rw [← hj]; exact hj₀.elim le_of_lt fun h => h.ge
  have hj' : j ≤ 0 := by exact_mod_cast hjR
  have hterm : IsNonpositiveInteger (m+n) := by
    refine ⟨(-j).toNat, ?_⟩
    rw [hj, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    simp
  have hx : m+n+1 = ((j+1 : ℤ) : ℝ) := by push_cast; linarith
  have hz : -(m+n) = ((-j : ℤ) : ℝ) := by push_cast; linarith
  simp only [C.csc_eq, C.cot_eq] at hF ⊢
  obtain ⟨⟨hF1, hF2⟩, hF3, hF4⟩ := hF
  let Z := fun v => b*(Real.sin (c+d*v))⁻¹
  let X := fun v => a+Z v
  have R : ∀ v, (FieldInterpretation.real.withHeadInterpretation E).fnDefined .csc (c+d*v) →
      P.powDefined (e * (Real.cos (c+d*v) * (Real.sin (c+d*v))⁻¹)) m →
      P.powDefined (X v) n → P.powDefined (a*(X v)⁻¹) (m+n+1) ∧
        P.powDefined (a*(X v)⁻¹) (-(m+n)) ∧ P.powDefined (2*(a*(X v)⁻¹)) (-(m+n)) ∧
        (a + -(Z v)) * (X v)⁻¹ < 1 := by
    intro v hs hy hX
    have s0 : Real.sin (c+d*v) ≠ 0 := C.csc_ne _ hs
    have k0 : Real.cos (c+d*v) ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul (K.ne_zero _ _ hy))
    have X0 := K.ne_zero _ _ hX
    have aX := mul_ne_zero a0 (inv_ne_zero X0)
    refine ⟨?_, ?_, ?_, cotangent_appell_second_lt_one hab a0 s0 k0 (Real.sin_sq_add_cos_sq _) rfl⟩
    · rw [hx]; exact K.int_defined _ _ aX
    · rw [hz]; exact K.int_defined _ _ aX
    · rw [hz]; exact K.int_defined _ _ (mul_ne_zero two_ne_zero aX)
  obtain ⟨rpos, rneg, rprod, r3⟩ := R t hF3.self_of_nhds hF2.self_of_nhds hF4.self_of_nhds
  have rn := (hF3.and (hF2.and hF4)).mono fun v h => R v h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨⟨⟨.inl two_pos, hF1, hF2.mono fun v hv => K.defined_add_one hv⟩, hF3, hF4⟩,
    .inl ⟨⟨d0,e0⟩,hm⟩⟩, ⟨hF3, hF4.mono fun v hv => .inl (K.ne_zero _ _ hv)⟩,
    rn.mono fun _ h => h.1⟩, ⟨hF3, hF4.mono fun v hv => .inl (K.ne_zero _ _ hv)⟩,
    rn.mono fun v h => ⟨by ring, hB, .inr hterm, .inl h.2.2.2⟩⟩, ?_⟩
  exact hasDerivAt_cotangent_appell_on_written_domain K A H C two_pos hab a0 b0 e0 d0 hB
    (C.csc_ne _ hF3.self_of_nhds) hF2.self_of_nhds hF4.self_of_nhds (fun _ => .inl two_pos)
    rpos rneg rprod (.inr hterm) r3

/-- The negative affine scale gives first argument 3 and a terminating first order. -/
noncomputable def cotangentTerminatingFirstOrderSample (s : String) : ℝ :=
  if s = "c" then Real.pi / 6 else if s = "a" then -1
  else if s = "m" then -(1/2) else if s = "n" then 1/2 else 1

theorem rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAtTerminatingFirstOrder_instance :
    let r := rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAtTerminatingFirstOrder
    let env := cotangentTerminatingFirstOrderSample
    (∀ h ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real env h) ∧
      DefinedWithPowers .real PowerExtension.real (Function.update env "x" 0) r.body := by
  have hcot : 0 < Real.cot (Real.pi / 6) := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_six, Real.sin_pi_div_six]
    positivity
  norm_num [rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedFormAtTerminatingFirstOrder, rubi04_05_01_04Rule011CotPowerTimesPowerOfLinearInCscClosedForm,
    cotangentTerminatingFirstOrderSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, RealFunctions.csc, Real.sin_pi_div_six,
    intValue?_eq_some_iff, hcot]

end OSR.Rubi
