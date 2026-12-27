module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedRules001To018
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Two binomial powers with only their written divisors -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus

/-- The formula without the original selection tests. -/
def rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction with
    id := "integration.rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:6"
    conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

/-- The formula without the original selection tests. -/
def rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction with
    id := "integration.rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:8"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)] }

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.conditions
      rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.body
      rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.result rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors, rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨ha, hb, hn0, hp⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hC.self_of_nhds)).const_mul
    ((a * f + -(b * e)) * (a * b * n * (p + 1))⁻¹)).add (h1.const_mul ((a * b * n * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq_pow_mul_zpow (1) hA0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow (-1) hC0
    (show q + -1 = q + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (a + b * P.pow t n) p = U, P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_real : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

private theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_off_all_cuts : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_complex : rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_off_all_cuts

end

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

end

section

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
private theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.conditions rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.body
      rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.result rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors, rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨hs, hb⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have ht := K.ne_zero _ _ hN0; have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨hN, hA⟩, hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩, hN⟩,
    fun Φ hΦ => ⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, hN, hC⟩, Or.inl ⟨hb, hs⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero hb hs)
  convert (((((hasDerivAt_id' t).const_mul f).mul
    (K.hasDerivAt_binomial_pow_sub_one hN0 (K.defined_add_one hA0))).mul
    (K.hasDerivAt_binomial_pow_sub_one hN0 hC0)).mul_const (P.pow (b * (n * (p + q + 1) + 1)) (-1))).add
    (hΦ.const_mul (P.pow (b * (n * (p + q + 1) + 1)) (-1))) using 1
  generalize P.pow (b * (n * (p + q + 1) + 1)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one p hAn, K.pow_eq_sub_one_mul q hCn]
  rw [K.pow_eq_sub_one_mul n ht]
  generalize P.pow (a + b * (P.pow t (n - 1) * t)) p = W, P.pow (c + d * (P.pow t (n - 1) * t)) (q - 1) = Y
  generalize P.pow t (n - 1) = T
  linear_combination (-(W * (Y * (c + d * (T * t))) * (e + f * (T * t)))) * hi

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_real : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

private theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_off_all_cuts : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

theorem rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_complex : rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_off_all_cuts

end

open OSR.FractionalPower OSR.Toolkit

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "q" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction.conditions := by
  norm_num [rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors, rubi01_01_03_05Rule005TwoBinomialPowersTimesBinomialReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" ∨ key = "q" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction.conditions := by
  norm_num [rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors, rubi01_01_03_05Rule007TwoBinomialPowersTimesBinomialReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

end OSR.Rubi
