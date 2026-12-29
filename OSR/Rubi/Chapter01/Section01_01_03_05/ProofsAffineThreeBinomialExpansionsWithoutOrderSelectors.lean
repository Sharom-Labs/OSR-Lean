module

public import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRule012ThreeBinomialPowersExpansion
public import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsRules010To011WithPowersOfBinomialByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BasePowers

@[expose] public section
noncomputable section

/-! # Affine binomial expansions on their written divisor charts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The affine expansion needs no selector on the orders of the written powers. -/
def rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors : CalculusRule :=
  { rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate with
    id := "integration.rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:30"
    conditions := [.ne (.var "b") (.int 0)] }

private theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors.conditions rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors.body
      rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors.result rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors, rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  have hb := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, ⟨hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩⟩,
    ⟨hN, hE⟩⟩, ⟨⟨⟨hN, hA⟩, ⟨hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩⟩, ⟨hN, hE⟩⟩⟩,
    fun Φ h1 h2 => ⟨Or.inl hb, ?_⟩⟩
  have hi := K.mul_pow_neg_one hb
  convert (h1.const_mul (d * P.pow b (-1))).add (h2.const_mul ((b * c + -(a * d)) * P.pow b (-1))) using 1
  generalize P.pow b (-1) = Di at hi ⊢
  simp only [← sub_eq_add_neg]
  rw [K.pow_add_one p hAn, K.pow_eq_sub_one_mul q hCn]
  generalize P.pow (a + b * P.pow t n) p = W, P.pow (c + d * P.pow t n) (q - 1) = Y,
    P.pow (e + f * P.pow t n) r = Z
  linear_combination (-(W * Y * Z * (c + d * P.pow t n))) * hi

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors_holds_real : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors_holds_off_all_cuts : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors.HoldsOffAllCuts .complex :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors_holds_complex : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors_holds_off_all_cuts

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The affine expansion needs no selector on the orders of the written powers. -/
def rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumeratorWithoutOrderSelectors : CalculusRule :=
  { rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator with
    id := "integration.rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumeratorWithoutOrderSelectors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:30"
    conditions := [] }

private theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumeratorWithoutOrderSelectors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumeratorWithoutOrderSelectors.conditions
      rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumeratorWithoutOrderSelectors.body
      rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumeratorWithoutOrderSelectors.result rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumeratorWithoutOrderSelectors.integrals := by
  intro env _ t hF
  simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumeratorWithoutOrderSelectors, rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul (c)).add (h2.const_mul (d)) using 1
  rw [K.pow_eq_pow_mul_zpow (-1) hC0 (show q + -1 = q + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * P.pow t n) q = U
  generalize P.pow t n = y at *
  simp only [zpow_neg, zpow_ofNat]
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumeratorWithoutOrderSelectors_holds_real : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumeratorWithoutOrderSelectors.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumeratorWithoutOrderSelectors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumeratorWithoutOrderSelectors_holds_complex : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumeratorWithoutOrderSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumeratorWithoutOrderSelectors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The affine expansion needs no selector on the orders of the written powers. -/
def rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors : CalculusRule :=
  { rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate with
    id := "integration.rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

private theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors.conditions rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors.body
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors.result rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors, rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  have hD := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨⟨hN, hA⟩, ⟨hN, hC.mono fun v hv => K.defined_add_one hv⟩⟩, ⟨hN, hE⟩⟩,
    ⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, ⟨hN, hC⟩⟩, ⟨hN, hE⟩⟩⟩, fun Φ h1 h2 => ⟨Or.inl hD, ?_⟩⟩
  have hi := K.mul_pow_neg_one hD
  convert (h1.const_mul (b * P.pow (b * c + -(a * d)) (-1))).add
    ((h2.const_mul (d * P.pow (b * c + -(a * d)) (-1))).neg) using 1
  generalize P.pow (b * c + -(a * d)) (-1) = Di at hi ⊢
  rw [K.pow_add_one p hAn, K.pow_add_one q hCn]
  generalize P.pow (a + b * P.pow t n) p = W, P.pow (c + d * P.pow t n) q = Y,
    P.pow (e + f * P.pow t n) r = Z
  linear_combination (-(W * Y * Z)) * hi

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors_holds_real : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors_holds_complex : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The affine expansion needs no selector on the orders of the written powers. -/
def rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors : CalculusRule :=
  { rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase with
    id := "integration.rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31"
    conditions := [.eq (.var "b") (.int 0)] }

private theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors.conditions
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors.body
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors.result rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors, rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  subst b
  simp only [zero_mul, add_zero] at hF ⊢
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  refine ⟨by tauto, fun Φ h1 => ⟨hA.self_of_nhds, ?_⟩⟩
  convert h1.const_mul (P.pow a p) using 1
  ring

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors_holds_real : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors_holds_complex : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors_holds_of_laws FieldInterpretation.complex PowerExtension.complex

end

/-- The proportional chart needs the scale to be compatible with the source power. -/
def rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale : CalculusRule :=
  { rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase with
    id := "integration.rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31"
    conditions := [.eq (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")),
      .ne (.var "b") (.int 0),
      .or (.int (.var "q")) (.gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0))] }

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem proportional_binomial_expansion (L : InterpretationLaws I P) (S : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x"
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale.conditions
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale.body
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale.result
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale.integrals := by
  intro env hc t hF
  simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale,
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨hbal, hb, hs⟩ := hc
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hInv := (L.pow_eq_of_zpow_eq (-1) hb (by simp) (by simp) :
    P.powDefined b (-1) ∧ P.pow b (-1) = b⁻¹)
  rw [hInv.2] at hs ⊢
  let k := d * b⁻¹
  have hrel (y : 𝕜) : c + d * y = k * (a + b * y) := by
    dsimp [k]
    field_simp
    linear_combination hbal
  have hscale : (∃ i : ℤ, q = i) ∨ I.lt 0 k := by
    rcases hs with ⟨i, hi⟩ | ⟨_, hp⟩
    · exact .inl ⟨i, (I.toInt?_eq _ _).1 hi⟩
    · exact .inr hp
  have powers {v : 𝕜} (ha : P.powDefined (a + b * P.pow v n) p)
      (hc' : P.powDefined (c + d * P.pow v n) q) :
      (P.powDefined k q ∧ P.pow (k * (a + b * P.pow v n)) q =
        P.pow k q * P.pow (a + b * P.pow v n) q) ∧
      (P.powDefined (a + b * P.pow v n) (p + q) ∧ P.pow (a + b * P.pow v n) (p + q) =
        P.pow (a + b * P.pow v n) p * P.pow (a + b * P.pow v n) q) := by
    rw [hrel] at hc'
    have hq := S k _ _ hscale hc'
    exact ⟨L.alg.mul_base k _ _ hscale hc' hq,
      L.pow_eq_of_two_exponent_integer_shift (v := a + b * P.pow v n) (e := p + q)
        (r := P.pow (a + b * P.pow v n) p * P.pow (a + b * P.pow v n) q)
        1 1 0 ha hq rfl (by simp) (by simp)⟩
  have hSum := hA.mp (hC.mono fun v hc' ha => (powers ha hc').2.1)
  have hp := powers hA.self_of_nhds hC.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨⟨Or.inl hb, hp.1.1⟩, ?_⟩⟩
  convert h1.const_mul (P.pow k q) using 1
  rw [hrel, hp.1.2, hp.2.2]
  ring

end

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale_holds_real :
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale.HoldsForAllExponents .real :=
  proportional_binomial_expansion .real .real

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale_holds_complex :
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCaseWithCompatibleScale.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (proportional_binomial_expansion .complex .complex)

end OSR.Rubi
