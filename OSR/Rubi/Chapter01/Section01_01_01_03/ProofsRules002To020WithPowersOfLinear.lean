module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRule081AndVersion4_16Rules001To004WithPowersOfLinear
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules001To025
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsVersion4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsVersion4_16Rule019LinearSquaredTimesTwoLinearPowersReduction
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsVersion4_16Rules006To008OfLinearAndTwoLinearPowersByReduction
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsVersion4_16Rules011To013OfLinearPowerAndTwoLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

/-! Rules that only undo a linear substitution. -/

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm_holds_complex_integer_exponents : rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm_holds_complex : rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm_holds_real : rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm_holds_real_integer_exponents : rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction_holds_complex_integer_exponents : rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction_holds_real_integer_exponents : rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm_holds_complex_integer_exponents : rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm_holds_real_integer_exponents : rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction_holds_complex_integer_exponents : rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction_holds_real_integer_exponents : rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction_holds_complex_integer_exponents : rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction_holds_real_integer_exponents : rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm_holds_real : rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate]) (by simp)
    rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm_holds_complex : rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate]) (by simp)
    rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction_holds_real : rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction_holds_complex : rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction_holds_real : rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate]) (by simp)
    rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction_holds_complex : rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate]) (by simp)
    rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction_holds_real : rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction_holds_complex : rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_off_all_cuts
