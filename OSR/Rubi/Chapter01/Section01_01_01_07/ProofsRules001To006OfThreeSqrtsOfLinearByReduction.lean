module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_07.StatedRules001To014AndVersion4_16Rules003To011
public import OSR.Toolkit.LinearPowerRuleCopies
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `r1117c6` with the conditions `d ≠ 0`, `f ≠ 0`, `h ≠ 0` and `2 m + 1 ≠ 0`. -/
def rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionCopy with
    id := "integration.rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate"
    conditions := rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionCopy.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "m"))
      (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.7 #6: lowering `m` by 2. -/
theorem rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate.conditions
      rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate.body
        rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate.result
      rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2, hn3, hn4⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (ic.root _ hbb.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => g + h * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a + b * t) (m + (-2)) = P.pow (a + b * t) m / (a + b * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + (-2)) = W2 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_real : rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_off_all_cuts : rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_complex : rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction_holds_complex : rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0))]
    (by simp [rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction, rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionCopy]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction_holds_real : rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0))]
    (by simp [rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction, rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionCopy]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_real.off_all_cuts_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction.conditions rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction.body rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction.result rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B, env "c" = c, env "d" = d,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : I.root (c + d
      * x) 2 ≠ 0 := fun h => H9
          (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn2 := L.ne_zero_of_root_ne_zero H6 hn1
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (e + f
      * x) 2 ≠ 0 := fun h => H9
          (by linear_combination (I.root (c + d * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn5 := L.ne_zero_of_root_ne_zero H7 hn4
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (g + h₀
      * x) 2 ≠ 0 := fun h => H9
          (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2) * h)
  have hn8 := L.ne_zero_of_root_ne_zero H8 hn7
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  refine ⟨⟨⟨⟨H6, H7⟩, H8⟩, H9⟩, ⟨⟨⟨⟨⟨H6, H7⟩, H8⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H5)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H5)⟩, ⟨fun _ => hn3,
      fun _ => hn6⟩, fun _ => hn9⟩, ?_⟩
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize I.root (c + d * x) 2 = X1 at *
  generalize I.root (e + f * x) 2 = X2 at *
  generalize I.root (g + h₀ * x) 2 = X3 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X3 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(d * x) + X1 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(f * x) + X2 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X3 ^ 2) + h₀ * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction_holds_real : rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction_holds_complex : rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.conditions rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.body rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.result rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B, env "c" = c, env "d" = d,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1.1) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := 3 * 2⁻¹) (r := I.root (c + d * x) 2 * (c + d
      * x)) 1 (L.root_pow _ _ H8 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H5
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1.2) hn4
          (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H6
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.2) hn7
          (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * (c + d * x) * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * (c + d * x) * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (c + d
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne_zero H8 hn3)) ((L.root_ne_zero H9 hn6)))
        ((L.root_ne_zero H10 hn9))) (hn2)
  have hn11 : b ^ 2 - 4 * a * 0 ≠ 0 := by
    rw [show b ^ 2 - 4 * a * 0 = b ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn12 : a + b * x ≠ 0 := fun h => E.quadratic a b 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn11
          (by linear_combination 1 * h)
  have hn13 : a + b * x ≠ 0 := fun h => hn12 (by linear_combination h)
  have hn14 : I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2
        * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hn13)) ((L.root_ne_zero H8 hn3)))
        ((L.root_ne_zero H9 hn6))) ((L.root_ne_zero H10 hn9))
  have hn15 : f * h₀ * I.root (c + d * x) 2 ≠ 0 := by
    rw [show f * h₀ * I.root (c + d * x) 2 = f * h₀ * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H6)) ((L.root_ne_zero H8 hn3))
  refine ⟨⟨⟨H7, ⟨⟨Or.inr hp1.1, H9⟩, H10⟩, hn10⟩, ⟨⟨⟨⟨H7, H8⟩, H9⟩, H10⟩, hn14⟩, H7, ⟨⟨H8, H9⟩,
      H10⟩, H11⟩, ⟨⟨⟨⟨⟨⟨⟨H7, H9⟩, H10⟩, H8, hn15⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (H6)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H5)) (H6)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H5)) (H6)⟩,
      ⟨⟨fun _ => hn13, fun _ => hn6⟩, fun _ => hn9⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + b * x) 2 ≠ 0 := (L.root_ne_zero H7 hn13)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H8 hn3)
  have hx3 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H9 hn6)
  have hx4 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H10 hn9)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H9
  have hs4 := L.root_sq _ H10
  generalize I.root (c + d * x) 2 = X1 at *
  generalize I.root (a + b * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs3
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs4
  generalize eD1 : (-(b * x) + X2 ^ 2) + b * x = D1 at *
  generalize eD2 : (-(f * x) + X3 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : (-(d * x) + X1 ^ 2) + d * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_real : rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_complex : rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
