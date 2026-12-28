module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules021To081
public import OSR.Toolkit.LinearCombinationFunctions
import Mathlib.Data.String.Basic
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSlope

@[expose] public noncomputable section

/-! # Quadratic normalization for real arctanh exponentials, including constant quadratics -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_arctanh_normalized_pos {a x : ℝ}
    (hx : FieldInterpretation.real.fnDefined .arctanh (a*x)) : 0 < 1 + -1 * a ^ 2 * x ^ 2 := by
  obtain ⟨h₁, h₂⟩ := (real_arctanh_defined_iff _).1 hx
  nlinarith [mul_pos (show 0 < 1 + a*x by linarith) (show 0 < 1 - a*x by linarith)]

private theorem real_arctanh_normalized_power {E : HeadInterpretation ℝ} {u v c p : ℝ} (j : ℤ)
    (he : u = c * v) (hv : 0 < v)
    (hU : (PowerExtension.realWithHeads E).powDefined u p) :
    (PowerExtension.realWithHeads E).powDefined u (p + -1 * j) ∧
      (c ^ (j : ℤ)) * (u ^ (p + -1 * j)) * (v ^ (p + -1 * j))⁻¹ * (v ^ p) = u ^ p := by
  have L := InterpretationLaws.realWithHeads E
  have uk := L.pow.ne_zero _ _ hU
  have ck : c ≠ 0 := fun h => uk (by rw [he, h, zero_mul])
  have vp : (PowerExtension.realWithHeads E).powDefined v p := .inl hv
  obtain ⟨h1, hu⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨_, h2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) vp vp (by push_cast; ring)
  simp only [zpow_one, zpow_zero, mul_one] at hu h2
  change (u ^ (p + -1 * j) : ℝ) = u^p * u^(-j : ℤ) at hu
  change (v ^ (p + -1 * j) : ℝ) = v^p * v^(-j : ℤ) at h2
  refine ⟨h1, ?_⟩
  rw [hu, h2]; simp only [zpow_zero, zpow_neg, mul_one]
  conv_lhs => rw [show u^j = c^j * v^j by rw [he, mul_zpow]]
  field_simp [zpow_ne_zero j ck, zpow_ne_zero j hv.ne', (Real.rpow_pos_of_pos hv p).ne']

def rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic : CalculusRule :=
  { rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:21"
    offCutComplex := []
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0)] }

def rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.heads : List HeadSemantics := []

theorem rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.heads rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic] at hc hF ⊢
  slope_values [rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting] at hc hF ⊢
  obtain ⟨⟨_, j, hj⟩, -, hbalance⟩ := hc
  have hA : I.fnDefined .arctanh (env "a" * x) := hF.2
  have hU : P.powDefined (env "c" + env "d" * x^2) (env "p") := hF.1
  have hv := real_arctanh_normalized_pos hA
  have e0 : env "c" + env "d" * x^2 = env "c" * (1 + -1 * env "a"^2 * x^2) := by
    linear_combination x^2 * hbalance
  have u0 := L.pow.ne_zero _ _ hU
  have c0 : env "c" ≠ 0 := fun h => u0 (by rw [e0, h, zero_mul])
  obtain ⟨hU', hPow⟩ := real_arctanh_normalized_power (E := E) j e0 hv hU
  have hV : P.powDefined (1 + -1 * env "a"^2 * x^2) (env "p") := .inl hv
  have hV' : P.powDefined (1 + -1 * env "a"^2 * x^2) (env "p" + -1 * j) := .inl hv
  have hC := L.pow.int_defined _ j c0
  rw [hj]
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have hd := logarithmic_derivative_eq_of_proportional (u' := env "d" * (2 * x^1 * 1))
        (v' := -1 * env "a"^2 * (2 * x^1 * 1)) u0 hv.ne' e0 (by linear_combination (2*x^1*1)*hbalance)
    linear_combination (env "p" + -1 * j) * hd
  · rw [L.pow.pow_int]
    change env "c" ^ j * P.pow (env "c" + env "d" * x^2) (env "p" + -1*j) *
      (P.pow (1 + -1 * env "a"^2 * x^2) (env "p" + -1*j))⁻¹ * _ = _
    change env "c" ^ j * P.pow (env "c" + env "d" * x^2) (env "p" + -1*j) *
      (P.pow (1 + -1 * env "a"^2 * x^2) (env "p" + -1*j))⁻¹ *
      P.pow (1 + -1 * env "a"^2 * x^2) (env "p") = P.pow (env "c" + env "d" * x^2) (env "p") at hPow
    linear_combination (I.exp (env "n" * I.fn .arctanh (env "a" * x))) * hPow

def rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic : CalculusRule :=
  { rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:31"
    offCutComplex := []
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0)] }

def rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.heads : List HeadSemantics := []

theorem rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.heads rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic] at hc hF ⊢
  slope_values [rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting] at hc hF ⊢
  obtain ⟨⟨_, j, hj⟩, -, hbalance⟩ := hc
  have hA : I.fnDefined .arctanh (env "a" * x) := hF.2
  have hU : P.powDefined (env "c" + env "d" * x^2) (env "p") := hF.1.2
  have hv := real_arctanh_normalized_pos hA
  have e0 : env "c" + env "d" * x^2 = env "c" * (1 + -1 * env "a"^2 * x^2) := by
    linear_combination x^2 * hbalance
  have u0 := L.pow.ne_zero _ _ hU
  have c0 : env "c" ≠ 0 := fun h => u0 (by rw [e0, h, zero_mul])
  obtain ⟨hU', hPow⟩ := real_arctanh_normalized_power (E := E) j e0 hv hU
  have hV : P.powDefined (1 + -1 * env "a"^2 * x^2) (env "p") := .inl hv
  have hV' : P.powDefined (1 + -1 * env "a"^2 * x^2) (env "p" + -1 * j) := .inl hv
  have hC := L.pow.int_defined _ j c0
  rw [hj]
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have hd := logarithmic_derivative_eq_of_proportional (u' := env "d" * (2 * x^1 * 1))
        (v' := -1 * env "a"^2 * (2 * x^1 * 1)) u0 hv.ne' e0 (by linear_combination (2*x^1*1)*hbalance)
    linear_combination (env "p" + -1 * j) * hd
  · rw [L.pow.pow_int]
    change env "c" ^ j * P.pow (env "c" + env "d" * x^2) (env "p" + -1*j) *
      (P.pow (1 + -1 * env "a"^2 * x^2) (env "p" + -1*j))⁻¹ * _ = _
    change env "c" ^ j * P.pow (env "c" + env "d" * x^2) (env "p" + -1*j) *
      (P.pow (1 + -1 * env "a"^2 * x^2) (env "p" + -1*j))⁻¹ *
      P.pow (1 + -1 * env "a"^2 * x^2) (env "p") = P.pow (env "c" + env "d" * x^2) (env "p") at hPow
    linear_combination ((P.pow x (env "m")) * I.exp (env "n" * I.fn .arctanh (env "a" * x))) * hPow

def rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic : CalculusRule :=
  { rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:34"
    offCutComplex := []
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0)] }

def rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.heads : List HeadSemantics := []

theorem rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.heads rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic] at hc hF ⊢
  slope_values [rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting] at hc hF ⊢
  obtain ⟨⟨_, j, hj⟩, -, hbalance⟩ := hc
  have hA : I.fnDefined .arctanh (env "a" * x) := hF.2
  have hU : P.powDefined (env "c" + env "d" * x^2) (env "p") := hF.1.2
  have hv := real_arctanh_normalized_pos hA
  have e0 : env "c" + env "d" * x^2 = env "c" * (1 + -1 * env "a"^2 * x^2) := by
    linear_combination x^2 * hbalance
  have u0 := L.pow.ne_zero _ _ hU
  have c0 : env "c" ≠ 0 := fun h => u0 (by rw [e0, h, zero_mul])
  obtain ⟨hU', hPow⟩ := real_arctanh_normalized_power (E := E) j e0 hv hU
  have hV : P.powDefined (1 + -1 * env "a"^2 * x^2) (env "p") := .inl hv
  have hV' : P.powDefined (1 + -1 * env "a"^2 * x^2) (env "p" + -1 * j) := .inl hv
  have hC := L.pow.int_defined _ j c0
  rw [hj]
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have hd := logarithmic_derivative_eq_of_proportional (u' := env "d" * (2 * x^1 * 1))
        (v' := -1 * env "a"^2 * (2 * x^1 * 1)) u0 hv.ne' e0 (by linear_combination (2*x^1*1)*hbalance)
    linear_combination (env "p" + -1 * j) * hd
  · rw [L.pow.pow_int]
    change env "c" ^ j * P.pow (env "c" + env "d" * x^2) (env "p" + -1*j) *
      (P.pow (1 + -1 * env "a"^2 * x^2) (env "p" + -1*j))⁻¹ * _ = _
    change env "c" ^ j * P.pow (env "c" + env "d" * x^2) (env "p" + -1*j) *
      (P.pow (1 + -1 * env "a"^2 * x^2) (env "p" + -1*j))⁻¹ *
      P.pow (1 + -1 * env "a"^2 * x^2) (env "p") = P.pow (env "c" + env "d" * x^2) (env "p") at hPow
    linear_combination ((I.ext.fn "u" [x]) * I.exp (env "n" * I.fn .arctanh (env "a" * x))) * hPow

def rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic : CalculusRule :=
  { rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:33"
    offCutComplex := []
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .int (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0)] }

def rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.heads : List HeadSemantics := []

theorem rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.conditions rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.body rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.result rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.integrals := by
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic] at hc hF ⊢
  slope_values [rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨q1, -, q2⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  obtain ⟨⟨u0, hT⟩, hA⟩ := hF
  obtain ⟨hV, hU⟩ := (L.arctanh_pow _ p hA)
  obtain ⟨hV2, hU2, n0, ex⟩ := L.exp_mul_arctanh n hA
  have ew : 1 + -1 * a * x = 1 + -(a * x) := by ring
  rw [ew, ex]
  have ev : c + d * x ^ 2 = c * (1 + -(a * x)) * (1 + a * x) := by
    linear_combination x ^ 2 * q2
  have t0 := L.pow.ne_zero _ _ hT
  have q5 : c ≠ 0 := fun h => t0 (by rw [ev, h, zero_mul, zero_mul])
  have w0 := L.pow.ne_zero _ _ hU
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hV hV (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hT hT (by push_cast; ring)
  have m4 := L.pow.int_defined c j q5
  obtain ⟨m5, g5⟩ := L.alg.add _ _ _ hV hV2
  obtain ⟨m6, g6⟩ := L.alg.add _ _ _ hU (L.pow_neg_defined hU2)
  rw [L.pow_neg hU2, show p + -(n * 2⁻¹) = p + -1 * n * 2⁻¹ by ring] at g6
  rw [show p + -(n * 2⁻¹) = p + -1 * n * 2⁻¹ by ring] at m6
  have ej : (c + d * x ^ 2) ^ j = c ^ j * (1 + -(a * x)) ^ j * (1 + a * x) ^ j := by
    rw [ev, mul_zpow, mul_zpow]
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have s := logDeriv_of_eq_const_mul_product (u' := d * (2 * x ^ 1)) (v' := -1 * a) (w' := a) t0 w0 v0 ev (by
      linear_combination 2 * x * q2)
    linear_combination (p + -1 * j) * s
  · have n1 := L.pow_ne hU
    have n2 := L.pow_ne hV
    have n3 := zpow_ne_zero j w0
    have n4 := zpow_ne_zero j v0
    have n5 := zpow_ne_zero j q5
    rw [g1, g2, g3, g5, g6, L.pow.pow_int]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    generalize P.pow (1 + -(a * x)) p = y1 at *
    generalize P.pow (1 + a * x) p = y2 at *
    generalize (1 + -(a * x)) ^ j = y3 at *
    generalize (1 + a * x) ^ j = y4 at *
    generalize c ^ j = y5 at *
    field_simp

theorem rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.heads rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic.heads], fun E _ => rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E)⟩

/-- Parameters for the constant quadratic `2`, at the noninteger order `1/3`. -/
def realArctanhExpSample (s : String) : ℝ :=
  if s = "p" then 1/3 else if s = "c" then 2 else if s = "a" then 0 else if s = "d" then 0 else 1

theorem rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic_instance_real :
    let R := rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P realArctanhExpSample c) ∧
      DefinedWithPowers I P (Function.update realArctanhExpSample "x" 1) R.body := by
  simp only [rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic, rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting, realArctanhExpSample, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num
  have h1 : intValue? (1 : ℝ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 rfl
  exact ⟨⟨⟨1, h1⟩, ⟨2, h2, by decide⟩⟩, .inl (by change (0 : ℝ) < 2 + 0; norm_num),
    by change (-1 : ℝ) < 0; norm_num, by change (0 : ℝ) < 1; norm_num⟩

theorem rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic_instance_real :
    let R := rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P realArctanhExpSample c) ∧
      DefinedWithPowers I P (Function.update realArctanhExpSample "x" 1) R.body := by
  simp only [rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic, rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting, realArctanhExpSample, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num
  have h1 : intValue? (1 : ℝ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 rfl
  exact ⟨⟨⟨1, h1⟩, ⟨2, h2, by decide⟩⟩, .inl (by change (0 : ℝ) < 2 + 0; norm_num),
    by change (-1 : ℝ) < 0; norm_num, by change (0 : ℝ) < 1; norm_num⟩

theorem rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic_instance_real :
    let R := rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P realArctanhExpSample c) ∧
      DefinedWithPowers I P (Function.update realArctanhExpSample "x" 1) R.body := by
  simp only [rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic, rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting, realArctanhExpSample, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num
  have h1 : intValue? (1 : ℝ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 rfl
  exact ⟨⟨⟨1, h1⟩, ⟨2, h2, by decide⟩⟩, .inl (by change (0 : ℝ) < 2 + 0; norm_num),
    by change (-1 : ℝ) < 0; norm_num, by change (0 : ℝ) < 1; norm_num⟩

theorem rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic_instance_real :
    let R := rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P realArctanhExpSample c) ∧
      DefinedWithPowers I P (Function.update realArctanhExpSample "x" 1) R.body := by
  simp only [rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithPossiblyConstantQuadratic, rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting, realArctanhExpSample, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num
  have h1 : intValue? (1 : ℝ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 rfl
  exact ⟨⟨⟨1, h1⟩, ⟨2, h2, by decide⟩⟩, .inl (by change (0 : ℝ) < 2 + 0; norm_num),
    by change (-1 : ℝ) < 0; norm_num, by change (0 : ℝ) < 1; norm_num⟩

end OSR.Rubi
