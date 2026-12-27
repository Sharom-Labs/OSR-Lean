module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
public import OSR.Toolkit.ReductionFormula
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.TrinomialSupport

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05 with non-degeneracy conditions (numerically checked) -/
def rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "x")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int 0)]
  priority := 9505
  description := "RUBI 1.1.3.5 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:29" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#29"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.conditions rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.body rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.result rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "x")) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1)))) ((rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.integrals[0]!).2) ((rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "a") (.int 2))) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := real_toInt?_neg_one
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := real_toInt?_two
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := real_toInt?_neg_two
  have h1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have h3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hpred : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by norm_num [h1]
  have hipred : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by norm_num [hm2]
  have rt (x : ℝ) : FieldInterpretation.real.root x 2 = Real.sqrt x := rfl
  have rd (x : ℝ) : FieldInterpretation.real.rootDefined x 2 ↔ 0 ≤ x := by
    change intValue? (2:ℝ) = some 2 ∧ 0 ≤ x ↔ _
    have h := intValue?_intCast (α := ℝ) 2
    norm_num at h
    simp [h]
  have hc := hcs (rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.conditions[0]!) (by simp [rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate])
  norm_num [rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate, Condition.Holds, Defined, eval, hm1, h2] at hc
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate, Defined, eval, h2, hm1, rt, rd] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate, Defined, IsDifferentiable, DerivativeLaws.real, derivativeExpr, eval, Expr.varList, h2, hm1, h1, h3, hm2, hpred, hipred, rt, rd]
  all_goals try solve | grind -ring (splits := 4)
  have hC := Real.sq_sqrt (show 0 ≤ env "c" + env "d"*t^2 by assumption)
  have hE := Real.sq_sqrt (show 0 ≤ env "e" + env "f"*t^2 by assumption)
  generalize Real.sqrt (env "c"+env "d"*t^2) = u at *
  generalize Real.sqrt (env "e"+env "f"*t^2) = v at *
  field_simp [*]
  rw [show env "c" = u^2 - env "d"*t^2 by linarith only [hC],
      show env "e" = v^2 - env "f"*t^2 by linarith only [hE]]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem Section01_01_02_05.real_root_sq_and_hasDerivAt (u : ℝ) (hu : FieldInterpretation.real.rootDefined u 2)
    (h0 : FieldInterpretation.real.root u 2 ≠ 0) : FieldInterpretation.real.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => FieldInterpretation.real.root w 2) (1 / (2 * FieldInterpretation.real.root u 2)) u := by
  simp only [FieldInterpretation.real] at hu h0 ⊢
  exact ⟨Real.sq_sqrt hu.2, Real.hasDerivAt_sqrt fun h => h0 (by simp [h])⟩

theorem Section01_01_02_05.complex_root_sq_and_hasDerivAt (u : ℂ) (hu : FieldInterpretation.complex.rootDefined u 2)
    (h0 : FieldInterpretation.complex.root u 2 ≠ 0) : FieldInterpretation.complex.root u 2 ^ 2 = u ∧
    HasDerivAt (fun w => FieldInterpretation.complex.root w 2) (1 / (2 * FieldInterpretation.complex.root u 2)) u := by
  simp only [FieldInterpretation.complex] at hu h0 ⊢
  have hs : u ∈ Complex.slitPlane := hu.2.resolve_right fun h => h0 (by simp [h, ComplexFunctions.sqrt])
  exact ⟨Complex.cpow_ofNat_inv_pow _ 2,
    (SymbolicDerivative.FnC.hasStrictDerivAt_sqrt_comp (hasStrictDerivAt_id u) hs).hasDerivAt⟩

/-- #29: raising the exponent of `a + b x^2` next to two square roots. -/
theorem rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 →
      I.root u 2 ^ 2 = u ∧ HasDerivAt (fun w => I.root w 2) (1 / (2 * I.root u 2)) u) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.conditions
      rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.body
      rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.result rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨ha, hr⟩, hs⟩ := hcs
  obtain ⟨⟨hR, hQ⟩, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ I.root (c + d * x ^ 2) 2 ≠ 0 ∧
      I.root (e + f * x ^ 2) 2 ≠ 0 := by
    filter_upwards [hD] with x h
    have h' : ((a + b * x ^ 2) ^ 2 ≠ 0 ∧ _) ∧ _ := h.elim id fun h =>
      let h' := mul_ne_zero_iff.1 (K.ne_zero _ _ h)
      ⟨mul_ne_zero_iff.1 h'.1, h'.2⟩
    exact ⟨fun h0 => h'.1.1 (by simp [h0]), h'.1.2, h'.2⟩
  obtain ⟨hA0, hR0, hQ0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨⟨hR, hQ⟩, hz.mono fun x h => Or.inl h.2⟩, ⟨hR, hQ⟩, hz.mono fun x h => Or.inl
    (And.intro (And.intro h.1 h.2.1) h.2.2)⟩,
    fun Φ h1 h2 => ⟨⟨⟨⟨hR, hQ⟩, hz.mono fun x h => Or.inl
      (And.intro (And.intro (And.intro ha hr) hs) h.1)⟩, Or.inl ⟨⟨ha, hr⟩, hs⟩⟩, ?_⟩⟩
  have poly (a b : 𝕜) : HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul b).const_add a
  obtain ⟨hR2, dR⟩ := root _ hR.self_of_nhds hR0
  obtain ⟨hQ2, dQ⟩ := root _ hQ.self_of_nhds hQ0
  have dR := dR.comp t (poly c d)
  have dQ := dQ.comp t (poly e f)
  have hRQ : I.root (c + d * t ^ 2) 2 * I.root (e + f * t ^ 2) 2 = (c + d * t ^ 2) *
      (e + f * t ^ 2) * (I.root (c + d * t ^ 2) 2 * I.root (e + f * t ^ 2) 2)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero hR0 hQ0)]
    linear_combination I.root (e + f * t ^ 2) 2 ^ 2 * hR2 + (c + d * t ^ 2) * hQ2
  have dRQ : HasDerivAt (fun v => I.root (c + d * v ^ 2) 2 * I.root (e + f * v ^ 2) 2)
      ((d * t * (e + f * t ^ 2) + f * t * (c + d * t ^ 2)) *
        (I.root (c + d * t ^ 2) 2 * I.root (e + f * t ^ 2) 2)⁻¹) t := by
    convert dR.mul dQ using 1
    · rfl
    simp only [Function.comp_apply]
    generalize I.root (c + d * t ^ 2) 2 = R at *
    generalize I.root (e + f * t ^ 2) 2 = Q at *
    rw [← hR2, ← hQ2]
    field_simp
  have h := ((((hasDerivAt_id' t).mul dRQ).mul ((poly a b).inv hA0)).const_mul
    (b ^ 2 * (2 * a * (b * c + -(a * d)) * (b * e + -(a * f)))⁻¹)).add
    ((h1.const_mul (-(d * f * (2 * a * (b * c + -(a * d)) * (b * e + -(a * f)))⁻¹))).add
    (h2.const_mul ((b ^ 2 * c * e + 3 * a ^ 2 * d * f + -(2 * a * b * (d * e + c * f))) *
      (2 * a * (b * c + -(a * d)) * (b * e + -(a * f)))⁻¹)))
  convert h using 1
  · funext v
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply, mul_inv]
    ring
  simp only [Pi.mul_apply, Pi.inv_apply]
  simp only [mul_inv] at hRQ ⊢
  rw [hRQ]
  generalize (I.root (c + d * t ^ 2) 2)⁻¹ = R
  generalize (I.root (e + f * t ^ 2) 2)⁻¹ = Q
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hr' : b * c + -(a * d) = r at hr ⊢
  generalize hs' : b * e + -(a * f) = s at hs ⊢
  field_simp
  rw [← hzA, ← hr', ← hs']
  ring

theorem rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate_holds_real : rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_02_05.real_root_sq_and_hasDerivAt

theorem rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate_holds_complex : rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_05Rule030OneOverProductOfQuadraticBinomialSquaredAndTwoSqrtsOfQuadraticBinomialReductionCopyFrom01_01_03_05Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_02_05.complex_root_sq_and_hasDerivAt

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction.conditions rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction.body rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction.result rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn1 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (H2)
  have hn2 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : 0 ^ 2 - 4 * e * f ≠ 0 := by
    rw [show 0 ^ 2 - 4 * e * f = (-4) * e * f by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn5 : e + f * x ^ 2 ≠ 0 := fun h => E.quadratic e 0 f x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn4
          (by linear_combination 1 * h)
  have hn6 : e + f * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 = I.root (c + d * x ^ 2) 2
        * I.root (e + f * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hn3)) ((L.root_ne_zero H8 hn6))
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination (a + b * x ^ 2) * h)
  have hn9 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 * I.root (e + f
        * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * I.root (e + f * x ^ 2) 2 * (a + b * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hn3)) ((L.root_ne_zero H8 hn6))) (hn8)
  have hn10 : 2 * a * (a + b * x ^ 2) ≠ 0 := by
    rw [show 2 * a * (a + b * x ^ 2) = 2 * a * (a + b * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn8)
  refine ⟨⟨⟨⟨H7, H8⟩, hn7⟩, ⟨H7, H8⟩, hn9⟩, ⟨⟨⟨⟨⟨H7, H8⟩, hn10⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (pow_ne_zero _ (H6))⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (pow_ne_zero _ (H6))⟩, fun _ => hn3,
      fun _ => hn6⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hn3)
  have hx2 : I.root (e + f * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hn6)
  have hn11 : a + b * x ^ 2 ≠ 0 := fun h => hn8 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(d * x ^ 2) + X1 ^ 2) + d * x ^ 2 = D1 at *
  generalize eD2 : (-(f * x ^ 2) + X2 ^ 2) + f * x ^ 2 = D2 at *
  generalize eD3 : a + b * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction_holds_real : rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction.HoldsForAllExponents .real := rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction_holds_complex : rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule029TwoSqrtsOfQuadraticBinomialOverQuadraticBinomialSquaredReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
