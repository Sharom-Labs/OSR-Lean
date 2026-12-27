module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules017To036WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRules005To008WithPowersOfLinear
import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRules012To014OfThreeLinearPowersAndLinearByReduction
import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRules015To019OfLinearByExpansion
import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsVersion4_16Rule012ThreeLinearPowersTimesLinearReduction
import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsVersion4_16Rules005To007WithPowersOfLinear
import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsVersion4_16Rules016To017OfLinearByExpansion
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction_holds_complex_integer_exponents : rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h2 := h (.int (.var "m")) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction_holds_real_integer_exponents : rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h2 := h (.int (.var "m")) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_04Version4_16Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_complex_integer_exponents : rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_real_integer_exponents : rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_01_04Version4_16Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_complex_integer_exponents : rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_real_integer_exponents : rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_04Version4_16Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_real : rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate]) (by simp)
    rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction_holds_complex : rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction, rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate]) (by simp)
    rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction_holds_real : rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate]) (by simp)
    rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction_holds_complex : rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate]) (by simp)
    rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_real : rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion_holds_complex : rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansion, rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_01_04Rule017TwoLinearPowersTimesLinearOverLinearExpansionNondegenerate_holds_off_all_cuts
