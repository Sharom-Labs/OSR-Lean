module

public import OSR.FractionalPower.PrincipalValues.Statement

public import OSR.Rubi.Chapter01.Section01_02_03_05.StatedRules002To008
public import OSR.Toolkit.TrinomialConstantTerm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Trinomial closed forms whose written order divisor can vanish -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.TrinomialConstantTerm Filter Topology

private def minusOneEnv {𝕜 : Type} [RCLike 𝕜] (s : String) : 𝕜 :=
  if s = "n2" then -2 else if s = "n3" then -3 else if s = "n" ∨ s = "p" then -1 else 1

private theorem written_order_fails {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {r : CalculusRule} {e f : Bool} {N : Expr}
    (hshape : r.shape = .antideriv ∧ r.x = "x") (hF : r.body = mul (weight e f) powered)
    (hG : r.result = mul N (.pow (mul (.pow (v "a") (.int 2)) (add (v "n") (.int 1))) (.int (-1))))
    (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers I P minusOneEnv c) :
    ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
  let K := L.pow
  let Q := fun t : 𝕜 => 1 + t⁻¹ + (t ^ (2 : ℕ))⁻¹
  have hQ : ContinuousAt Q 1 := by dsimp [Q]; fun_prop (disch := norm_num)
  have hq : Q 1 ≠ 0 := by
    have h : Q 1 = (3 : 𝕜) := by norm_num [Q]
    rw [h]; norm_num
  apply not_holdsOnDomain_of_closed_form_undefined hshape.1 minusOneEnv (1 : 𝕜) hc
  · rw [hF, hshape.2]
    filter_upwards [hQ.eventually_ne hq, (continuousAt_id (x := (1 : 𝕜))).eventually_ne one_ne_zero] with t hq' ht
    have hn : P.powDefined t (-1) := by simpa using K.int_defined t (-1 : ℤ) ht
    have hs : P.powDefined t (-2) := by simpa using K.int_defined t (-2 : ℤ) ht
    have hg : P.powDefined t (-3) := by simpa using K.int_defined t (-3 : ℤ) ht
    have hp : P.powDefined (Q t) (-1) := by simpa using K.int_defined (Q t) (-1 : ℤ) hq'
    dsimp [Q] at hp

    have he : P.pow t (-2) = t ^ (-2 : ℤ) := by simpa using K.pow_int t (-2)
    cases e <;> cases f <;> simp [weight, DefinedWithPowers, evalWithPowers, Expr.closed,
      Function.update, minusOneEnv, hn, hs, hg, K.pow_neg_one, he, hp]
  · rw [hG, hshape.2]
    intro h
    have hz : evalWithPowers I P (Function.update minusOneEnv "x" (1 : 𝕜))
        (mul (.pow (v "a") (.int 2)) (add (v "n") (.int 1))) ≠ 0 := by
      have hn := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h.2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      exact hn.2 (by decide)
    exact hz (by simp [evalWithPowers, Function.update, minusOneEnv])

/-- The release formula and mathematical selectors, identical to the list-edition rule. -/
def rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedForm with
    id := rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m:5"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "n3") (.app2 .mul (.int 3) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "g")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2))) (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)] }

/-- At `n = p = -1`, `n2 = -2`, `n3 = -3` and all other parameters one,
the result divides by zero and the source is regular near `x = 1`. -/
theorem rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrinted.HoldsForAllExponents .real :=
  written_order_fails InterpretationLaws.real (r := rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrinted) ⟨rfl, rfl⟩ (e := true) (f := true) rfl rfl (by
    norm_num [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrinted, rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedForm, minusOneEnv, ConditionHoldsWithPowers,
      evalWithPowers, DefinedWithPowers, PowerDerivativeLaws.real.pow_two])

/-- At the same parameters the written order divisor is zero over ℂ,
while the source is defined in a neighborhood of `x = 1`. -/

theorem rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrinted.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <|
    written_order_fails InterpretationLaws.complex (r := rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrinted) ⟨rfl, rfl⟩ (e := true) (f := true) rfl rfl (by
      norm_num [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrinted, rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedForm, minusOneEnv, ConditionHoldsWithPowers,
        evalWithPowers, DefinedWithPowers, PowerDerivativeLaws.complex.pow_two])

/-- Extract the constant weight without dividing by `n+1`. -/
def rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm : CalculusRule :=
  { rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrinted with
    id := rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrinted.id ++ "ExtractConstantTerm"
    shape := .antiderivRec
    result := add primitive (mul (.int 1) (v "I1"))
    integrals := [("I1", mul (sub (tail true true) correction) powered)]
    conditions := rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrinted.conditions }

theorem rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm_holds_real :
    rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm.HoldsForAllExponents .real :=
  reduction_holds InterpretationLaws.real (by simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm, rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrinted, interceptTest]) true true

theorem rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm_holds_complex :
    rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    reduction_holds InterpretationLaws.complex (by simp [rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm, rubi01_02_03_05Rule005XPowerSumTimesTrinomialPowerClosedFormAsPrinted, interceptTest]) true true

/-- The release formula and mathematical selectors, identical to the list-edition rule. -/
def rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedForm with
    id := rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m:6"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "n3") (.app2 .mul (.int 3) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "g")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2))) (.int 1))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)] }

/-- At `n = p = -1`, `n2 = -2`, `n3 = -3` and all other parameters one,
the result divides by zero and the source is regular near `x = 1`. -/
theorem rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrinted.HoldsForAllExponents .real :=
  written_order_fails InterpretationLaws.real (r := rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrinted) ⟨rfl, rfl⟩ (e := false) (f := true) rfl rfl (by
    norm_num [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrinted, rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedForm, minusOneEnv, ConditionHoldsWithPowers,
      evalWithPowers, DefinedWithPowers, PowerDerivativeLaws.real.pow_two])

/-- At the same parameters the written order divisor is zero over ℂ,
while the source is defined in a neighborhood of `x = 1`. -/

theorem rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrinted.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <|
    written_order_fails InterpretationLaws.complex (r := rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrinted) ⟨rfl, rfl⟩ (e := false) (f := true) rfl rfl (by
      norm_num [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrinted, rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedForm, minusOneEnv, ConditionHoldsWithPowers,
        evalWithPowers, DefinedWithPowers, PowerDerivativeLaws.complex.pow_two])

/-- Extract the constant weight without dividing by `n+1`. -/
def rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm : CalculusRule :=
  { rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrinted with
    id := rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrinted.id ++ "ExtractConstantTerm"
    shape := .antiderivRec
    result := add primitive (mul (.int 1) (v "I1"))
    integrals := [("I1", mul (sub (tail false true) correction) powered)]
    conditions := rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrinted.conditions }

theorem rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm_holds_real :
    rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm.HoldsForAllExponents .real :=
  reduction_holds InterpretationLaws.real (by simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm, rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrinted, interceptTest]) false true

theorem rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm_holds_complex :
    rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    reduction_holds InterpretationLaws.complex (by simp [rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm, rubi01_02_03_05Rule006XPowerSumTimesTrinomialPowerClosedFormAsPrinted, interceptTest]) false true

/-- The release formula and mathematical selectors, identical to the list-edition rule. -/
def rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedForm with
    id := rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m:7"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "n3") (.app2 .mul (.int 3) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "g")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2))) (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)] }

/-- At `n = p = -1`, `n2 = -2`, `n3 = -3` and all other parameters one,
the result divides by zero and the source is regular near `x = 1`. -/
theorem rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrinted.HoldsForAllExponents .real :=
  written_order_fails InterpretationLaws.real (r := rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrinted) ⟨rfl, rfl⟩ (e := true) (f := false) rfl rfl (by
    norm_num [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrinted, rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedForm, minusOneEnv, ConditionHoldsWithPowers,
      evalWithPowers, DefinedWithPowers, PowerDerivativeLaws.real.pow_two])

/-- At the same parameters the written order divisor is zero over ℂ,
while the source is defined in a neighborhood of `x = 1`. -/

theorem rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrinted.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <|
    written_order_fails InterpretationLaws.complex (r := rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrinted) ⟨rfl, rfl⟩ (e := true) (f := false) rfl rfl (by
      norm_num [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrinted, rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedForm, minusOneEnv, ConditionHoldsWithPowers,
        evalWithPowers, DefinedWithPowers, PowerDerivativeLaws.complex.pow_two])

/-- Extract the constant weight without dividing by `n+1`. -/
def rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm : CalculusRule :=
  { rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrinted with
    id := rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrinted.id ++ "ExtractConstantTerm"
    shape := .antiderivRec
    result := add primitive (mul (.int 1) (v "I1"))
    integrals := [("I1", mul (sub (tail true false) correction) powered)]
    conditions := rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrinted.conditions }

theorem rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm_holds_real :
    rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm.HoldsForAllExponents .real :=
  reduction_holds InterpretationLaws.real (by simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm, rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrinted, interceptTest]) true false

theorem rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm_holds_complex :
    rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    reduction_holds InterpretationLaws.complex (by simp [rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm, rubi01_02_03_05Rule007XPowerSumTimesTrinomialPowerClosedFormAsPrinted, interceptTest]) true false

/-- The release formula and mathematical selectors, identical to the list-edition rule. -/
def rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedForm with
    id := rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.5 P(x) (a+b x^n+c x^(2 n))^p.m:8"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.var "n3") (.app2 .mul (.int 3) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "g")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 1))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 2))) (.int 1))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1))) (.int 1)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "p") (.int 0)] }

/-- At `n = p = -1`, `n2 = -2`, `n3 = -3` and all other parameters one,
the result divides by zero and the source is regular near `x = 1`. -/
theorem rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrinted.HoldsForAllExponents .real :=
  written_order_fails InterpretationLaws.real (r := rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrinted) ⟨rfl, rfl⟩ (e := false) (f := false) rfl rfl (by
    norm_num [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrinted, rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedForm, minusOneEnv, ConditionHoldsWithPowers,
      evalWithPowers, DefinedWithPowers, PowerDerivativeLaws.real.pow_two])

/-- At the same parameters the written order divisor is zero over ℂ,
while the source is defined in a neighborhood of `x = 1`. -/

theorem rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrinted.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <|
    written_order_fails InterpretationLaws.complex (r := rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrinted) ⟨rfl, rfl⟩ (e := false) (f := false) rfl rfl (by
      norm_num [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrinted, rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedForm, minusOneEnv, ConditionHoldsWithPowers,
        evalWithPowers, DefinedWithPowers, PowerDerivativeLaws.complex.pow_two])

/-- Extract the constant weight without dividing by `n+1`. -/
def rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm : CalculusRule :=
  { rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrinted with
    id := rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrinted.id ++ "ExtractConstantTerm"
    shape := .antiderivRec
    result := add primitive (mul (.int 1) (v "I1"))
    integrals := [("I1", mul (sub (tail false false) correction) powered)]
    conditions := rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrinted.conditions }

theorem rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm_holds_real :
    rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm.HoldsForAllExponents .real :=
  reduction_holds InterpretationLaws.real (by simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm, rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrinted, interceptTest]) false false

theorem rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm_holds_complex :
    rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    reduction_holds InterpretationLaws.complex (by simp [rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrintedExtractConstantTerm, rubi01_02_03_05Rule008BinomialTimesTrinomialPowerClosedFormAsPrinted, interceptTest]) false false

end OSR.Rubi
