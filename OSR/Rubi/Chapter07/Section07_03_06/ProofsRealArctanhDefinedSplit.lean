module

public import OSR.Rubi.Chapter07.Section07_03_06.ProofsRealArctanhExponentialScales
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealPowers
public import OSR.Rubi.Chapter07.Section07_03_06.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules021To081
public import OSR.Toolkit.LinearCombinationFunctions
import Mathlib.Data.String.Basic
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSlope

@[expose] public noncomputable section

/-! # Defined split orders for real arctanh exponentials -/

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

theorem real_normalized_defined_split {E : HeadInterpretation ℝ} {u v c p k : ℝ}
    (he : u = c * v) (hv : 0 < v) (hU : (PowerExtension.realWithHeads E).powDefined u p)
    (hk : (∃ j : ℤ, k = j) ∨ 0 < c) :
    (PowerExtension.realWithHeads E).powDefined c k ∧
      (PowerExtension.realWithHeads E).powDefined u (p + -1 * k) ∧
      c ^ k * u ^ (p + -1 * k) * (v ^ (p + -1 * k))⁻¹ * v ^ p = u ^ p := by
  rcases hk with ⟨j, rfl⟩ | hc
  · have c0 : c ≠ 0 := fun h => (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hU
      (by rw [he, h, zero_mul])
    obtain ⟨hu, H⟩ := real_arctanh_normalized_power (E := E) j he hv hU
    exact ⟨.inr ⟨c0, j, rfl⟩, hu, by simpa only [Real.rpow_intCast] using H⟩
  · refine ⟨.inl hc, .inl (he ▸ mul_pos hc hv), ?_⟩
    rw [he, Real.mul_rpow hc.le hv.le, ← mul_assoc, mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hv _).ne',
      ← Real.rpow_add hc, show k + (p + -1 * k) = p by ring, Real.mul_rpow hc.le hv.le]

def splitOrder : Expr := .fn "k" (.args [.var "p"])
def definedArctanhSplit : List Condition :=
  [.eq splitOrder splitOrder, .or (.int splitOrder) (.defined (.app1 .ln (.var "c"))),
   .eq (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")) (.var "d")) (.int 0)]

def rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit : CalculusRule :=
  { rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:21"
    offCutComplex := []
    conditions := definedArctanhSplit }

def rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit.heads : List HeadSemantics := []

theorem rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit.heads rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit] at hc hF ⊢
  simp only [definedArctanhSplit, splitOrder] at hc
  slope_values [rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting] at hc hF ⊢
  obtain ⟨hK, hSplit, hbalance⟩ := hc
  let k := (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]
  have hk : (∃ j : ℤ, k = j) ∨ 0 < env "c" := hSplit.imp And.right And.right
  have hA : I.fnDefined .arctanh (env "a" * x) := hF.2
  have hU : P.powDefined (env "c" + env "d" * x^2) (env "p") := hF.1
  have hv := real_arctanh_normalized_pos hA
  have e0 : env "c" + env "d" * x^2 = env "c" * (1 + -1 * env "a"^2 * x^2) := by
    linear_combination x^2 * hbalance
  have u0 := L.pow.ne_zero _ _ hU
  have c0 : env "c" ≠ 0 := fun h => u0 (by rw [e0, h, zero_mul])
  obtain ⟨hC, hU', hPow⟩ := real_normalized_defined_split (E := E) e0 hv hU hk
  have hV : P.powDefined (1 + -1 * env "a"^2 * x^2) (env "p") := .inl hv
  have hV' : P.powDefined (1 + -1 * env "a"^2 * x^2) (env "p" + -1 * k) := .inl hv
  dsimp [k] at hC hU' hV' hPow
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have hd := logarithmic_derivative_eq_of_proportional (u' := env "d" * (2 * x^1 * 1))
        (v' := -1 * env "a"^2 * (2 * x^1 * 1)) u0 hv.ne' e0 (by linear_combination (2*x^1*1)*hbalance)
    linear_combination (env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) * hd
  · change env "c" ^ k * P.pow (env "c" + env "d" * x^2) (env "p" + -1*k) *
      (P.pow (1 + -1 * env "a"^2 * x^2) (env "p" + -1*k))⁻¹ * _ = _
    change env "c" ^ k * P.pow (env "c" + env "d" * x^2) (env "p" + -1*k) *
      (P.pow (1 + -1 * env "a"^2 * x^2) (env "p" + -1*k))⁻¹ *
      P.pow (1 + -1 * env "a"^2 * x^2) (env "p") = P.pow (env "c" + env "d" * x^2) (env "p") at hPow
    linear_combination (I.exp (env "n" * I.fn .arctanh (env "a" * x))) * hPow

def rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit : CalculusRule :=
  { rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:31"
    offCutComplex := []
    conditions := definedArctanhSplit }

def rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit.heads : List HeadSemantics := []

theorem rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit.heads rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit] at hc hF ⊢
  simp only [definedArctanhSplit, splitOrder] at hc
  slope_values [rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting] at hc hF ⊢
  obtain ⟨hK, hSplit, hbalance⟩ := hc
  let k := (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]
  have hk : (∃ j : ℤ, k = j) ∨ 0 < env "c" := hSplit.imp And.right And.right
  have hA : I.fnDefined .arctanh (env "a" * x) := hF.2
  have hU : P.powDefined (env "c" + env "d" * x^2) (env "p") := hF.1.2
  have hv := real_arctanh_normalized_pos hA
  have e0 : env "c" + env "d" * x^2 = env "c" * (1 + -1 * env "a"^2 * x^2) := by
    linear_combination x^2 * hbalance
  have u0 := L.pow.ne_zero _ _ hU
  have c0 : env "c" ≠ 0 := fun h => u0 (by rw [e0, h, zero_mul])
  obtain ⟨hC, hU', hPow⟩ := real_normalized_defined_split (E := E) e0 hv hU hk
  have hV : P.powDefined (1 + -1 * env "a"^2 * x^2) (env "p") := .inl hv
  have hV' : P.powDefined (1 + -1 * env "a"^2 * x^2) (env "p" + -1 * k) := .inl hv
  dsimp [k] at hC hU' hV' hPow
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have hd := logarithmic_derivative_eq_of_proportional (u' := env "d" * (2 * x^1 * 1))
        (v' := -1 * env "a"^2 * (2 * x^1 * 1)) u0 hv.ne' e0 (by linear_combination (2*x^1*1)*hbalance)
    linear_combination (env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) * hd
  · change env "c" ^ k * P.pow (env "c" + env "d" * x^2) (env "p" + -1*k) *
      (P.pow (1 + -1 * env "a"^2 * x^2) (env "p" + -1*k))⁻¹ * _ = _
    change env "c" ^ k * P.pow (env "c" + env "d" * x^2) (env "p" + -1*k) *
      (P.pow (1 + -1 * env "a"^2 * x^2) (env "p" + -1*k))⁻¹ *
      P.pow (1 + -1 * env "a"^2 * x^2) (env "p") = P.pow (env "c" + env "d" * x^2) (env "p") at hPow
    linear_combination ((P.pow x (env "m")) * I.exp (env "n" * I.fn .arctanh (env "a" * x))) * hPow

def rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit : CalculusRule :=
  { rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:34"
    offCutComplex := []
    conditions := definedArctanhSplit }

def rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit.heads : List HeadSemantics := []

theorem rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit.heads rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit] at hc hF ⊢
  simp only [definedArctanhSplit, splitOrder] at hc
  slope_values [rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting] at hc hF ⊢
  obtain ⟨hK, hSplit, hbalance⟩ := hc
  let k := (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]
  have hk : (∃ j : ℤ, k = j) ∨ 0 < env "c" := hSplit.imp And.right And.right
  have hA : I.fnDefined .arctanh (env "a" * x) := hF.2
  have hU : P.powDefined (env "c" + env "d" * x^2) (env "p") := hF.1.2
  have hv := real_arctanh_normalized_pos hA
  have e0 : env "c" + env "d" * x^2 = env "c" * (1 + -1 * env "a"^2 * x^2) := by
    linear_combination x^2 * hbalance
  have u0 := L.pow.ne_zero _ _ hU
  have c0 : env "c" ≠ 0 := fun h => u0 (by rw [e0, h, zero_mul])
  obtain ⟨hC, hU', hPow⟩ := real_normalized_defined_split (E := E) e0 hv hU hk
  have hV : P.powDefined (1 + -1 * env "a"^2 * x^2) (env "p") := .inl hv
  have hV' : P.powDefined (1 + -1 * env "a"^2 * x^2) (env "p" + -1 * k) := .inl hv
  dsimp [k] at hC hU' hV' hPow
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have hd := logarithmic_derivative_eq_of_proportional (u' := env "d" * (2 * x^1 * 1))
        (v' := -1 * env "a"^2 * (2 * x^1 * 1)) u0 hv.ne' e0 (by linear_combination (2*x^1*1)*hbalance)
    linear_combination (env "p" + -1 * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [env "p"]) * hd
  · change env "c" ^ k * P.pow (env "c" + env "d" * x^2) (env "p" + -1*k) *
      (P.pow (1 + -1 * env "a"^2 * x^2) (env "p" + -1*k))⁻¹ * _ = _
    change env "c" ^ k * P.pow (env "c" + env "d" * x^2) (env "p" + -1*k) *
      (P.pow (1 + -1 * env "a"^2 * x^2) (env "p" + -1*k))⁻¹ *
      P.pow (1 + -1 * env "a"^2 * x^2) (env "p") = P.pow (env "c" + env "d" * x^2) (env "p") at hPow
    linear_combination ((I.ext.fn "u" [x]) * I.exp (env "n" * I.fn .arctanh (env "a" * x))) * hPow

def rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit : CalculusRule :=
  { rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting with
    id := "integration.rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:33"
    offCutComplex := []
    conditions := definedArctanhSplit }

def rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit.heads : List HeadSemantics := []

theorem rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit.heads rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InverseFunctionLawsNearPoint.realWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit] at hc hF ⊢
  simp only [definedArctanhSplit, splitOrder] at hc
  slope_values [rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting] at hc hF ⊢
  obtain ⟨q1, qk, q2⟩ := hc
  have qk' : (∃ j : ℤ, I.ext.fn "k" [env "p"] = j) ∨ 0 < env "c" :=
    qk.imp And.right And.right
  generalize env "a" = a, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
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
  have ⟨ha, hb⟩ := (real_arctanh_defined_iff _).1 hA
  have hneg : 0 < 1 + -(a * x) := by linarith
  have hpos : 0 < 1 + a * x := by linarith
  obtain ⟨hC, hT', H⟩ := real_normalized_defined_split (E := E)
    (show c + d * x ^ 2 = c * ((1 + -(a * x)) * (1 + a * x)) by rw [ev, mul_assoc])
    (mul_pos hneg hpos) hT qk'
  have hU' : P.powDefined (1 + -(a * x)) (p + -1 * k) := .inl hneg
  have hV' : P.powDefined (1 + a * x) (p + -1 * k) := .inl hpos
  have hu' := L.pow_ne hU'
  have hv' := L.pow_ne hV'
  simp only [Real.mul_rpow hneg.le hpos.le] at H
  obtain ⟨m5, g5⟩ := L.alg.add _ _ _ hV hV2
  obtain ⟨m6, g6⟩ := L.alg.add _ _ _ hU (L.pow_neg_defined hU2)
  rw [L.pow_neg hU2, show p + -(n * 2⁻¹) = p + -1 * n * 2⁻¹ by ring] at g6
  rw [show p + -(n * 2⁻¹) = p + -1 * n * 2⁻¹ by ring] at m6
  refine ⟨by grind, by grind, ?_, ?_⟩
  · have D := logDeriv_of_eq_const_mul_product (u' := d * (2 * x ^ 1))
      (v' := -1 * a) (w' := a) t0 w0 v0 ev (by linear_combination 2 * x * q2)
    linear_combination (p + -1 * k) * D
  · rw [g5, g6]
    simp only [realWithHeads_pow]
    linear_combination (I.ext.fn "u" [x] * ((1 + a * x) ^ (n * 2⁻¹) *
      ((1 + -(a * x)) ^ (n * 2⁻¹))⁻¹)) * H

theorem rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit_instance_real :
    let R := rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P realArctanhExpSample c) ∧
      DefinedWithPowers I P (Function.update realArctanhExpSample "x" 1) R.body := by
  simp only [rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit, rubi07_03_06Rule021QuadraticBinomialPowerTimesExpOfArctanhRewriting, realArctanhExpSample, definedArctanhSplit, splitOrder, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 rfl
  exact ⟨⟨2, h2, by decide⟩, .inl (by change (0 : ℝ) < 2 + 0; norm_num),
    by change (-1 : ℝ) < 0; norm_num, by change (0 : ℝ) < 1; norm_num⟩

theorem rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit_instance_real :
    let R := rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P realArctanhExpSample c) ∧
      DefinedWithPowers I P (Function.update realArctanhExpSample "x" 1) R.body := by
  simp only [rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit, rubi07_03_06Rule032XPowerTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting, realArctanhExpSample, definedArctanhSplit, splitOrder, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 rfl
  exact ⟨⟨2, h2, by decide⟩, .inl (by change (0 : ℝ) < 2 + 0; norm_num),
    by change (-1 : ℝ) < 0; norm_num, by change (0 : ℝ) < 1; norm_num⟩

theorem rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit_instance_real :
    let R := rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P realArctanhExpSample c) ∧
      DefinedWithPowers I P (Function.update realArctanhExpSample "x" 1) R.body := by
  simp only [rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit, rubi07_03_06Rule035FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting, realArctanhExpSample, definedArctanhSplit, splitOrder, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 rfl
  exact ⟨⟨2, h2, by decide⟩, .inl (by change (0 : ℝ) < 2 + 0; norm_num),
    by change (-1 : ℝ) < 0; norm_num, by change (0 : ℝ) < 1; norm_num⟩

theorem rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit_instance_real :
    let R := rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P realArctanhExpSample c) ∧
      DefinedWithPowers I P (Function.update realArctanhExpSample "x" 1) R.body := by
  simp only [rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewritingWithDefinedSplit, rubi07_03_06Rule034FunctionTimesQuadraticBinomialPowerTimesExpOfArctanhRewriting, realArctanhExpSample, definedArctanhSplit, splitOrder, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 rfl
  exact ⟨⟨2, h2, by decide⟩, .inl (by change (0 : ℝ) < 2 + 0; norm_num),
    by change (-1 : ℝ) < 0; norm_num, by change (0 : ℝ) < 1; norm_num⟩

end OSR.Rubi
