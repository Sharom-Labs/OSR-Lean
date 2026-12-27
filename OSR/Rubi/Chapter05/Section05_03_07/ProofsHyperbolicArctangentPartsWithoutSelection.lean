module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules049To051OfLinearPowerByReduction
import OSR.Toolkit.ComplexArctanDerivative
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # Integration by parts for hyperbolic arguments -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions : CalculusRule := { rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy with
  id := "integration.rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:47"
  offCutComplex := []
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions.heads : List HeadSemantics := rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy.heads

theorem rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) (F : TrigAndExpLaws I)
    (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions.conditions rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions.body
        rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions.result rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions, rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hf, hm1⟩ := hcs
  obtain ⟨h1, h2, h3⟩ := hF
  have g1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 1 h
  have g2 : ∀ᶠ v in 𝓝 t, I.fnDefined .sech (2 * a + 2 * b * v) :=
    (h2.and h3).mono fun v h => F.sech_of _ (Section05_03_07.hasDerivAt_arctan_tanh_of_linear F A h.1 h.2).1
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp only [hf, hm1]; tauto, ?_⟩⟩
  have hp := hasDerivAt_fun_comp (f := fun v => e + f * v) (K.deriv _ _ g1.self_of_nhds) (Section05_03_07.hasDerivAt_const_add_const_mul e f t)
  have ha := (Section05_03_07.hasDerivAt_arctan_tanh_of_linear F A h2.self_of_nhds h3.self_of_nhds).2
  refine (((hp.fun_mul ha).mul_const _).fun_add (hΦ.const_mul _).fun_neg).congr_deriv ?_
  rw [add_sub_cancel_right]
  generalize P.pow (e + f * t) (m + 1) = U
  generalize P.pow (e + f * t) m = V
  generalize I.arctan (I.fn .tanh (a + b * t)) = W
  generalize I.fn .sech (2 * a + 2 * b * t) = Z
  field_simp
  ring

theorem rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions.heads rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions.heads, rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy.heads],
    fun E _ => rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions.heads rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions.heads, rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy.heads],
    fun E _ => rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopyWithDenominatorConditions_holds_of_laws _ _ (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (ArctanDerivativeLaws.complex_with_heads E)⟩

def rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions : CalculusRule := { rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction with
  id := "integration.rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:49"
  offCutComplex := []
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions.heads : List HeadSemantics := rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction.heads

theorem rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) (F : TrigAndExpLaws I)
    (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions.conditions rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions.body rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions.result rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions, rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hf, hm1⟩ := hcs
  obtain ⟨h1, h2, h3⟩ := hF
  have g1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 1 h
  have g2 : ∀ᶠ v in 𝓝 t, I.fnDefined .sech (2 * a + 2 * b * v) :=
    (h2.and h3).mono fun v h => F.sech_of _ (Section05_03_07.hasDerivAt_arctan_coth_of_linear F A h.1 h.2).1
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp only [hf, hm1]; tauto, ?_⟩⟩
  have hp := hasDerivAt_fun_comp (f := fun v => e + f * v) (K.deriv _ _ g1.self_of_nhds) (Section05_03_07.hasDerivAt_const_add_const_mul e f t)
  have ha := (Section05_03_07.hasDerivAt_arctan_coth_of_linear F A h2.self_of_nhds h3.self_of_nhds).2
  refine (((hp.fun_mul ha).mul_const _).fun_add (hΦ.const_mul _)).congr_deriv ?_
  rw [add_sub_cancel_right]
  generalize P.pow (e + f * t) (m + 1) = U
  generalize P.pow (e + f * t) m = V
  generalize I.arctan (I.fn .coth (a + b * t)) = W
  generalize I.fn .sech (2 * a + 2 * b * t) = Z
  field_simp
  ring

theorem rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions.heads rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions.heads, rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction.heads],
    fun E _ => rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (TrigAndExpLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions.heads rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions.heads, rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction.heads],
    fun E _ => rubi05_03_07Rule051LinearPowerTimesArctanOfCothReductionWithDenominatorConditions_holds_of_laws _ _ (PowerDerivativeLaws.complexWithHeads E)
      (TrigAndExpLaws.complexWithHeads E) (ArctanDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
