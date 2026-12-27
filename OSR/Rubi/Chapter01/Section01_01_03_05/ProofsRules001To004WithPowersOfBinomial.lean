module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedRules001To018
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
open OSR.Toolkit

theorem Section01_01_03_05.partial_fraction_linear_div_linear_mul (a b e f y R : ℝ) (hb : b ≠ 0) (hA : a+b*y ≠ 0) :
    (e+f*y)*((a+b*y)*R)⁻¹ =
    f*b⁻¹*R⁻¹ + (b*e-a*f)*b⁻¹*((a+b*y)*R)⁻¹ := by
  have h : (e+f*y)*(a+b*y)⁻¹ = f*b⁻¹ + (b*e-a*f)*b⁻¹*(a+b*y)⁻¹ := by
    generalize hbase : a+b*y = U at hA ⊢
    field_simp [hb, hA]
    linear_combination f*hbase
  simp only [mul_inv_rev]
  linear_combination R⁻¹*h

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 9506
  description := "RUBI 1.1.3.5 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:3" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#3"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
open OSR.Toolkit

theorem rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.Holds .real := by
  refine SymbolicDerivative.two_integral_expansion_holds_with_definedness (I := FieldInterpretation.real) rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.body
    (rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.integrals[0]!).2 (rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.integrals[1]!).2
    (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1))))
    (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))
      (.pow (.var "b") (.int (-1)))) (by decide) (by decide) ?_
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hb0]
  · simp [Defined, eval, hm1, hb0]
  · filter_upwards [hF] with w hw
    simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate, Defined, eval, hm1] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate, Defined, eval, hm1] at hw ⊢
    tauto
  · simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate, eval, hm1]
    have hD := hF.self_of_nhds
    simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate, Defined, eval, hm1] at hD
    obtain ⟨n, hn, _⟩ := hD.1
    simp only [hn] at hD ⊢
    have hA : env "a" + env "b" * t ^ n ≠ 0 := by
      tauto
    let y := t ^ n
    let R := FieldInterpretation.real.root (env "c" + env "d"*y) 2
    have h := Section01_01_03_05.partial_fraction_linear_div_linear_mul (env "a") (env "b") (env "e") (env "f") y R hb0 hA
    norm_num [y, R, mul_inv_rev] at h ⊢
    simp only [mul_comm] at h ⊢
    linear_combination h

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.5 #1: rewriting as the same integral. -/
theorem rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated.conditions
      rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated.body rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated.result
      rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated_holds_real : rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated_holds_complex : rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule001ThreeBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #3: `e + f x^n = f / b (a + b x^n) + (e - a f / b)`. -/
theorem rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.conditions
      rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.body
      rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.result rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hN, ⟨-, hR⟩, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, a + b * P.pow x n ≠ 0 ∧ I.root (c + d * P.pow x n) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => by simpa using K.ne_zero _ _ h
  obtain ⟨hA0, hR0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨⟨hN, hR⟩, hz.mono fun x h => Or.inl h.2⟩, ⟨hN, hR⟩, hD⟩, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (f * b⁻¹)).add (h2.const_mul ((b * e + -(a * f)) * b⁻¹)) using 1
  generalize I.root (c + d * P.pow t n) 2 = R at hR0 ⊢
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  ring

theorem rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_real : rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_complex : rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_off_all_cuts

end

/-! Rules that only undo a linear substitution. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion_holds_complex : rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion, rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion_holds_real : rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion, rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion_holds_real_integer_exponents : rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansion, rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_03_05Rule003BinomialOverProductOfBinomialAndSqrtBinomialExpansionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion.conditions rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion.body rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion.result rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  obtain ⟨-, -, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨⟨H9, H10⟩, H11, H12⟩, H13⟩ := hF
  have hn1 : I.root (c + d
      * P.pow x n) 2 ≠ 0 := fun h => H13 (by linear_combination I.root (a + b * P.pow x n) 2 * h)
  refine ⟨⟨⟨⟨H8, H10⟩, ⟨H8, H12⟩, hn1⟩, ⟨⟨H8, H10⟩, H8, H12⟩, H13⟩, ⟨H5, H5⟩, ?_⟩
  have hn3 : I.root (a + b
      * P.pow x n) 2 ≠ 0 := fun h => H13 (by linear_combination I.root (c + d * P.pow x n) 2 * h)
  have hs1 := L.root_sq _ H10
  generalize P.pow x n = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(X1 * b) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion_holds_real : rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion.HoldsForAllExponents .real := rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion_holds_complex : rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_05Rule004BinomialOverTwoSqrtsOfBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
