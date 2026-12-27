module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules001To012OfArctanhOrArccothOfBinomialPowerOrLinearInExp
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules013To024OfArctanhOrArccothOfQuotientOfXBySqrtQuadraticBinomial
import OSR.FractionalPower.Functions
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Logarithm splitting and proportional radical factors -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Split the inverse hyperbolic tangent into logarithms without restricting the monomial's exponent. -/
def rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower : CalculusRule :=
  { rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04 with
    id := "integration.rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower"
    conditions := []
    description := "Split the inverse hyperbolic tangent into logs with any defined monomial weight" }

private theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (iv : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower.conditions
      rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower.body rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower.result
      rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower.integrals := by
  intro env _ t hF
  simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower, rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hla : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + a + b * P.pow f (c + d * x)) := hbc.mono fun x h => by
    have h := (iv.arctanh_ln _ h).1
    rwa [show 1 + (a + b * P.pow f (c + d * x)) = 1 + a + b * P.pow f (c + d * x) by ring] at h
  have hlb : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -a + -(b * P.pow f (c + d * x))) := hbc.mono fun x h =>
    by
    have h := (iv.arctanh_ln _ h).2.1
    rwa [show 1 + -(a + b * P.pow f (c + d * x)) = 1 + -a + -(b * P.pow f (c + d * x)) by ring] at h
  have hlc := (iv.arctanh_ln _ hbc.self_of_nhds).2.2
  have hld : 1 + (a + b * P.pow f (c + d * t)) = 1 + a + b * P.pow f (c + d * t) := by ring
  have hle : 1 + -(a + b * P.pow f (c + d * t)) = 1 + -a + -(b * P.pow f (c + d * t)) := by ring
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  rw [hlc, hld, hle]
  ring

theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower_holds_real : rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower.HoldsForAllExponents .real :=
  rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionValueLaws.real

theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower_holds_complex : rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["f"] ["c", "d"] (by decide) <|
  rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    InverseFunctionValueLaws.complex

/-- Split the inverse hyperbolic tangent into logarithms without restricting the monomial's exponent. -/
def rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionForAnyPower : CalculusRule :=
  { rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion with
    id := "integration.rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionForAnyPower"
    conditions := []
    description := "Split the inverse hyperbolic tangent into logs with any defined monomial weight" }

private theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionForAnyPower_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (iv : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionForAnyPower.conditions
      rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionForAnyPower.body rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionForAnyPower.result
      rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionForAnyPower.integrals :=
  rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04ForAnyPower_holds_of_laws I P K iv

theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionForAnyPower_holds_real : rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionForAnyPower.HoldsForAllExponents .real :=
  rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionForAnyPower_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionValueLaws.real

theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionForAnyPower_holds_complex : rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionForAnyPower.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["f"] ["c", "d"] (by decide) <|
  rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionForAnyPower_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    InverseFunctionValueLaws.complex

omit [CharZero 𝕜] in
/-- The quotient of the two defined square roots has zero derivative when `b d = a e`. -/
private theorem proportional_radical_derivative {I : FieldInterpretation 𝕜} (ic : InverseFunctionDerivativeLaws I)
    {a b d e t : 𝕜} (h : b * d = a * e)
    (hU : I.rootDefined (a + b * t ^ 2) 2) (hV : I.rootDefined (d + e * t ^ 2) 2)
    (hU0 : I.root (a + b * t ^ 2) 2 ≠ 0) (hV0 : I.root (d + e * t ^ 2) 2 ≠ 0) :
    HasDerivAt (fun x => I.root (a + b * x ^ 2) 2 * (I.root (d + e * x ^ 2) 2)⁻¹) 0 t := by
  have hu := ic.radicand_ne_zero_of_root_ne_zero hU hU0
  have hv := ic.radicand_ne_zero_of_root_ne_zero hV hV0
  have h1 := hasDerivAt_fun_comp (f := fun x => a + b * x ^ 2) (ic.root _ hU hu)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a)
  have h2 := hasDerivAt_fun_comp (f := fun x => d + e * x ^ 2) (ic.root _ hV hv)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul e).const_add d)
  refine (h1.fun_mul (h2.fun_inv hV0)).congr_deriv ?_
  have hu2 := ic.root_sq _ hU
  have hv2 := ic.root_sq _ hV
  generalize I.root (a + b * t ^ 2) 2 = U at *
  generalize I.root (d + e * t ^ 2) 2 = V at *
  field_simp
  grind

/-- Extract the locally constant radical ratio using only proportional radicands. -/
def rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04WithProportionalRadicals : CalculusRule :=
  { rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04 with
    id := "integration.rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04WithProportionalRadicals"
    conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))]
    description := "Extract the ratio of square roots of proportional radicands" }

private theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04WithProportionalRadicals_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04WithProportionalRadicals.conditions
      rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04WithProportionalRadicals.body rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04WithProportionalRadicals.result
      rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04WithProportionalRadicals.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04WithProportionalRadicals, rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  have hR := proportional_radical_derivative ic hcs hba.self_of_nhds hbe.self_of_nhds
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, (hR.fun_mul h1).congr_deriv ?_⟩⟩
  field_simp [K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds]; ring


theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04WithProportionalRadicals_holds_real : rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04WithProportionalRadicals.HoldsForAllExponents .real :=
  rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04WithProportionalRadicals_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04WithProportionalRadicals_holds_complex : rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04WithProportionalRadicals.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingCopyFrom07_03_04WithProportionalRadicals_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- Extract the locally constant radical ratio using only proportional radicands. -/
def rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals : CalculusRule :=
  { rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting with
    id := "integration.rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals"
    conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))]
    description := "Extract the ratio of square roots of proportional radicands" }

private theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals.conditions
      rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals.body rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals.result
      rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals, rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  have hR := proportional_radical_derivative ic hcs hba.self_of_nhds hbe.self_of_nhds
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, (hR.fun_mul h1).congr_deriv ?_⟩⟩
  field_simp [K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds]; ring


theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals_holds_real : rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals.HoldsForAllExponents .real :=
  rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals_holds_complex : rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule023PowerOfArctanhOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- Extract the locally constant radical ratio using only proportional radicands. -/
def rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals : CalculusRule :=
  { rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting with
    id := "integration.rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals"
    conditions := [.eq (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.var "a") (.var "e"))]
    description := "Extract the ratio of square roots of proportional radicands" }

private theorem rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals.conditions
      rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals.body rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals.result
      rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals, rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, Toolkit.productExpression, Toolkit.powerExpression, Toolkit.hyperbolicArctangentExpression, Toolkit.rootExpression, Toolkit.sumExpression, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩, hbf, hbg⟩ := hF
  have hR := proportional_radical_derivative ic hcs hba.self_of_nhds hbf.self_of_nhds
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbg.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, (hR.fun_mul h1).congr_deriv ?_⟩⟩
  field_simp [K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds]; ring


theorem rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals_holds_real : rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals.HoldsForAllExponents .real :=
  rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals_holds_complex : rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule024PowerOfArccothOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingWithProportionalRadicals_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
