module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Rewriting by a locally constant quotient of square roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands : CalculusRule := { rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting with
  id := "integration.rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:23"
  offCutComplex := []
  conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))] }

noncomputable def rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.heads : List HeadSemantics := rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads

theorem rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.conditions
      rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.body rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.result
      rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.integrals := by
  intro env hcs t hF
  simp [rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands, rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne_zero_of_root_ne_zero hbe.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => a + b * v ^ 2) (ic.root _ hba.self_of_nhds hbbu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + e * v ^ 2) (ic.root _ hbe.self_of_nhds hbfu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbf0)).fun_mul
    h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf h1
  generalize P.pow (I.arctan (c * t * (I.root (a + b * t ^ 2) 2)⁻¹)) m = W1 at *
  generalize I.arctan (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) = z1 at *
  generalize I.root (a + b * t ^ 2) 2 = z2 at *
  generalize I.root (d + e * t ^ 2) 2 = z3 at *
  field_simp
  grind

theorem rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.heads rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.heads, rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads],
    fun E _ => rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.heads rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.heads, rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads],
    fun E _ => rubi05_03_07Rule023PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands_holds_of_laws _ _ (PowerDerivativeLaws.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands : CalculusRule := { rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting with
  id := "integration.rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m:24"
  offCutComplex := []
  conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))] }

noncomputable def rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.heads : List HeadSemantics := rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads

theorem rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.conditions
      rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.body rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.result
      rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.integrals := by
  intro env hcs t hF
  simp [rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands, rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩, hbf, hbg⟩ := hF
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  obtain ⟨⟨hbca0, hbcb0⟩, hbcc0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf2 := ic.root_sq _ hbf.self_of_nhds
  have hbgu0 := ic.radicand_ne_zero_of_root_ne_zero hbf.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds)
  have hbg0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => a + b * v ^ 2) (ic.root _ hba.self_of_nhds hbbu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + e * v ^ 2) (ic.root _ hbf.self_of_nhds hbgu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbg0)).fun_mul
    h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbg h1
  generalize P.pow (I.arctan ((c * t * (I.root (a + b * t ^ 2) 2)⁻¹)⁻¹)) m = W1 at *
  generalize I.arctan ((c * t * (I.root (a + b * t ^ 2) 2)⁻¹)⁻¹) = z1 at *
  generalize I.root (a + b * t ^ 2) 2 = z2 at *
  generalize I.root (d + e * t ^ 2) 2 = z3 at *
  field_simp
  grind

theorem rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.heads rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.heads, rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads],
    fun E _ => rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.heads rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands.heads, rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.heads],
    fun E _ => rubi05_03_07Rule024PowerOfArccotOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicands_holds_of_laws _ _ (PowerDerivativeLaws.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
