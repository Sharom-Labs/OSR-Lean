module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules005To029AndUnreleasedRules023To029
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: a locally constant factor before the integral

`(d + e x²)^p` with `e = -c² d`, or `(d₁ + e₁ x)^p (d₂ + e₂ x)^p` with `e₁ = c d₁` and `e₂ = -c d₂`, is an integer power of
a constant times a locally constant factor times `(-1 + c x)^p (1 + c x)^p`. Over ℝ and over ℂ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (cc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.conditions rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.body rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.result rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨⟨kd, j, hj⟩, he⟩ := hc
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  clear hF
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hN.self_of_nhds)
  obtain ⟨h1, -⟩ := cc.arccosh_factors_defined_and_hasDerivAt L c0 hN
  have A0 := L.pow.ne_zero _ _ (h1 0).1
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have dZ0 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Z0 := L.pow.ne_zero _ _ dZ0
  have ed : env "p" + -1 * I.ext.fn "k" [env "p"] = env "p" + ((-j : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have dk0 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p" + -1 * I.ext.fn "k" [env "p"]) := ed ▸ L.pow.shift_defined _ _ (-j) dZ0
  have H := IsArccoshWeightAt.of_quadratic_radicand (a := 1) (b := 0) L cc c0 hN he Z0 (by simp)
  have hφ := H.factor dk0
  have eY : env "d" + env "e" * t ^ 2 = -1 * env "d" * ((1 + env "c" * t) * (-1 + env "c" * t)) := by linear_combination t ^ 2 * he
  have d0 : -1 * env "d" ≠ 0 := left_ne_zero_of_mul (eY ▸ Z0)
  have eK := congrArg (· ^ j) eY
  simp only [mul_zpow (-1 * env "d"), mul_zpow (1 + env "c" * t)] at eK
  have dK : P.powDefined (-1 * env "d") (I.ext.fn "k" [env "p"]) := hj ▸ L.pow.int_defined _ _ d0
  have qK : P.pow (-1 * env "d") (I.ext.fn "k" [env "p"]) = (-1 * env "d") ^ j := by rw [hj, L.pow.pow_int]
  have sh : ∀ z, z ≠ 0 → P.pow z (env "p") = P.pow z (env "p" + -1 * I.ext.fn "k" [env "p"]) * z ^ j := fun z z0 => by
    rw [← L.pow.pow_add_int _ _ _ z0]
    congr 1
    rw [hj]
    ring
  have y1 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).1
  have y2 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).2
  refine ⟨fun _ => 0, fun v => P.pow (-1 * env "d") (I.ext.fn "k" [env "p"]) * (P.pow (env "d" + env "e" * v ^ 2) (env "p" + -1 * I.ext.fn "k" [env "p"]) *
      (P.pow (1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) * P.pow (-1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]))⁻¹), 0, fun v z => by ring, hasDerivAt_const _ _,
    (hφ.const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact (h1 _).1
  | exact (h1 _).2
  | exact .inr (h1 _).1
  | exact .inr (h1 _).2
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hφ H hN
     beta_reduce
     rw [sh _ Z0, sh _ A0, sh _ B0, qK]
     generalize (env "d" + env "e" * t ^ 2) ^ j = k3 at *
     generalize (1 + env "c" * t) ^ j = k1 at *
     generalize (-1 + env "c" * t) ^ j = k2 at *
     generalize (-1 * env "d") ^ j = k5 at *
     generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * I.ext.fn "k" [env "p"]) = z3 at *
     generalize P.pow (1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y3 at *
     generalize P.pow (-1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y4 at *
     generalize P.pow (env "f" + env "g" * t) (env "m") = M at *
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     simp only [eK]
     field_simp
     ring)

theorem rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.heads rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.heads], fun E _ => rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.heads rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.heads], fun E _ => rubi07_02_05Rule012LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (cc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.conditions rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.body rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.result rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨⟨kd, j, hj⟩, he⟩ := hc
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  clear hF
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hN.self_of_nhds)
  obtain ⟨h1, -⟩ := cc.arccosh_factors_defined_and_hasDerivAt L c0 hN
  have A0 := L.pow.ne_zero _ _ (h1 0).1
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  have dZ0 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Z0 := L.pow.ne_zero _ _ dZ0
  have ed : env "p" + -1 * I.ext.fn "k" [env "p"] = env "p" + ((-j : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have dk0 : P.powDefined (env "d" + env "e" * t ^ 2) (env "p" + -1 * I.ext.fn "k" [env "p"]) := ed ▸ L.pow.shift_defined _ _ (-j) dZ0
  have H := IsArccoshWeightAt.of_quadratic_radicand (a := 1) (b := 0) L cc c0 hN he Z0 (by simp)
  have hφ := H.factor dk0
  have eY : env "d" + env "e" * t ^ 2 = -1 * env "d" * ((1 + env "c" * t) * (-1 + env "c" * t)) := by linear_combination t ^ 2 * he
  have d0 : -1 * env "d" ≠ 0 := left_ne_zero_of_mul (eY ▸ Z0)
  have eK := congrArg (· ^ j) eY
  simp only [mul_zpow (-1 * env "d"), mul_zpow (1 + env "c" * t)] at eK
  have dK : P.powDefined (-1 * env "d") (I.ext.fn "k" [env "p"]) := hj ▸ L.pow.int_defined _ _ d0
  have qK : P.pow (-1 * env "d") (I.ext.fn "k" [env "p"]) = (-1 * env "d") ^ j := by rw [hj, L.pow.pow_int]
  have sh : ∀ z, z ≠ 0 → P.pow z (env "p") = P.pow z (env "p" + -1 * I.ext.fn "k" [env "p"]) * z ^ j := fun z z0 => by
    rw [← L.pow.pow_add_int _ _ _ z0]
    congr 1
    rw [hj]
    ring
  have y1 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).1
  have y2 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).2
  refine ⟨fun _ => 0, fun v => P.pow (-1 * env "d") (I.ext.fn "k" [env "p"]) * (P.pow (env "d" + env "e" * v ^ 2) (env "p" + -1 * I.ext.fn "k" [env "p"]) *
      (P.pow (1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) * P.pow (-1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]))⁻¹), 0, fun v z => by ring, hasDerivAt_const _ _,
    (hφ.const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact (h1 _).1
  | exact (h1 _).2
  | exact .inr (h1 _).1
  | exact .inr (h1 _).2
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hφ H hN
     beta_reduce
     rw [sh _ Z0, sh _ A0, sh _ B0, qK]
     generalize (env "d" + env "e" * t ^ 2) ^ j = k3 at *
     generalize (1 + env "c" * t) ^ j = k1 at *
     generalize (-1 + env "c" * t) ^ j = k2 at *
     generalize (-1 * env "d") ^ j = k5 at *
     generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * I.ext.fn "k" [env "p"]) = z3 at *
     generalize P.pow (1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y3 at *
     generalize P.pow (-1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y4 at *
     generalize I.ln (env "h" * P.pow (env "f" + env "g" * t) (env "m")) = M at *
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     simp only [eK]
     field_simp
     ring)

theorem rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.heads rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.heads], fun E _ => rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.heads rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting.heads], fun E _ => rubi07_02_05Rule013LogOfLinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshRewriting_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (cc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.result rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨⟨kd, j, hj⟩, h₁, h₂⟩ := hc
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  clear hF
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hN.self_of_nhds)
  obtain ⟨h1, -⟩ := cc.arccosh_factors_defined_and_hasDerivAt L c0 hN
  have A0 := L.pow.ne_zero _ _ (h1 0).1
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  replace h₁ : env "e1" = env "c" * env "d1" := by linear_combination h₁
  replace h₂ : env "e2" = -1 * env "c" * env "d2" := by linear_combination h₂
  have dZ0 : P.powDefined (env "d1" + env "e1" * t) (env "p") := by tauto
  have Z0 := L.pow.ne_zero _ _ dZ0
  have dZ1 : P.powDefined (env "d2" + env "e2" * t) (env "p") := by tauto
  have Z1 := L.pow.ne_zero _ _ dZ1
  have ed : env "p" + -1 * I.ext.fn "k" [env "p"] = env "p" + ((-j : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have dk0 : P.powDefined (env "d1" + env "e1" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) := ed ▸ L.pow.shift_defined _ _ (-j) dZ0
  have dk1 : P.powDefined (env "d2" + env "e2" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) := ed ▸ L.pow.shift_defined _ _ (-j) dZ1
  have H := IsArccoshWeightAt.of_two_linear_radicands (a := 1) (b := 0) L cc c0 hN h₁ h₂ Z0 Z1 (by simp)
  have hφ := H.factor ⟨dk0, dk1⟩
  have eY : (env "d1" + env "e1" * t) * (env "d2" + env "e2" * t) = -1 * env "d1" * env "d2" * ((1 + env "c" * t) * (-1 + env "c" * t)) := by
    rw [h₁, h₂]
    ring
  have d0 : -1 * env "d1" * env "d2" ≠ 0 := left_ne_zero_of_mul (eY ▸ mul_ne_zero Z0 Z1)
  have eK := congrArg (· ^ j) eY
  simp only [mul_zpow (-1 * env "d1" * env "d2"), mul_zpow (1 + env "c" * t), mul_zpow (env "d1" + env "e1" * t)] at eK
  have dK : P.powDefined (-1 * env "d1" * env "d2") (I.ext.fn "k" [env "p"]) := hj ▸ L.pow.int_defined _ _ d0
  have qK : P.pow (-1 * env "d1" * env "d2") (I.ext.fn "k" [env "p"]) = (-1 * env "d1" * env "d2") ^ j := by rw [hj, L.pow.pow_int]
  have sh : ∀ z, z ≠ 0 → P.pow z (env "p") = P.pow z (env "p" + -1 * I.ext.fn "k" [env "p"]) * z ^ j := fun z z0 => by
    rw [← L.pow.pow_add_int _ _ _ z0]
    congr 1
    rw [hj]
    ring
  have y1 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).1
  have y2 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).2
  refine ⟨fun _ => 0, fun v => P.pow (-1 * env "d1" * env "d2") (I.ext.fn "k" [env "p"]) * (P.pow (env "d1" + env "e1" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) * P.pow (env "d2" + env "e2" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) *
      (P.pow (1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) * P.pow (-1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]))⁻¹), 0, fun v z => by ring, hasDerivAt_const _ _,
    (hφ.const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact (h1 _).1
  | exact (h1 _).2
  | exact .inr (h1 _).1
  | exact .inr (h1 _).2
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hφ H hN
     beta_reduce
     rw [sh _ Z0, sh _ Z1, sh _ A0, sh _ B0, qK]
     generalize (env "d1" + env "e1" * t) ^ j = k3 at *
     generalize (env "d2" + env "e2" * t) ^ j = k4 at *
     generalize (1 + env "c" * t) ^ j = k1 at *
     generalize (-1 + env "c" * t) ^ j = k2 at *
     generalize (-1 * env "d1" * env "d2") ^ j = k5 at *
     generalize P.pow (env "d1" + env "e1" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = z3 at *
     generalize P.pow (env "d2" + env "e2" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = z4 at *
     generalize P.pow (1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y3 at *
     generalize P.pow (-1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y4 at *
     generalize P.pow (env "f" + env "g" * t) (env "m") = M at *
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     field_simp
     linear_combination -(z3 * z4 * M * N) * eK)

theorem rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.heads rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.heads], fun E _ => rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.heads rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.heads], fun E _ => rubi07_02_05Rule022ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (cc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.result rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨⟨kd, j, hj⟩, h₁, h₂⟩ := hc
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hF.mono fun v hv => by tauto
  clear hF
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hN.self_of_nhds)
  obtain ⟨h1, -⟩ := cc.arccosh_factors_defined_and_hasDerivAt L c0 hN
  have A0 := L.pow.ne_zero _ _ (h1 0).1
  have B0 := L.pow.ne_zero _ _ (h1 0).2
  replace h₁ : env "e1" = env "c" * env "d1" := by linear_combination h₁
  replace h₂ : env "e2" = -1 * env "c" * env "d2" := by linear_combination h₂
  have dZ0 : P.powDefined (env "d1" + env "e1" * t) (env "p") := by tauto
  have Z0 := L.pow.ne_zero _ _ dZ0
  have dZ1 : P.powDefined (env "d2" + env "e2" * t) (env "p") := by tauto
  have Z1 := L.pow.ne_zero _ _ dZ1
  have ed : env "p" + -1 * I.ext.fn "k" [env "p"] = env "p" + ((-j : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have dk0 : P.powDefined (env "d1" + env "e1" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) := ed ▸ L.pow.shift_defined _ _ (-j) dZ0
  have dk1 : P.powDefined (env "d2" + env "e2" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) := ed ▸ L.pow.shift_defined _ _ (-j) dZ1
  have H := IsArccoshWeightAt.of_two_linear_radicands (a := 1) (b := 0) L cc c0 hN h₁ h₂ Z0 Z1 (by simp)
  have hφ := H.factor ⟨dk0, dk1⟩
  have eY : (env "d1" + env "e1" * t) * (env "d2" + env "e2" * t) = -1 * env "d1" * env "d2" * ((1 + env "c" * t) * (-1 + env "c" * t)) := by
    rw [h₁, h₂]
    ring
  have d0 : -1 * env "d1" * env "d2" ≠ 0 := left_ne_zero_of_mul (eY ▸ mul_ne_zero Z0 Z1)
  have eK := congrArg (· ^ j) eY
  simp only [mul_zpow (-1 * env "d1" * env "d2"), mul_zpow (1 + env "c" * t), mul_zpow (env "d1" + env "e1" * t)] at eK
  have dK : P.powDefined (-1 * env "d1" * env "d2") (I.ext.fn "k" [env "p"]) := hj ▸ L.pow.int_defined _ _ d0
  have qK : P.pow (-1 * env "d1" * env "d2") (I.ext.fn "k" [env "p"]) = (-1 * env "d1" * env "d2") ^ j := by rw [hj, L.pow.pow_int]
  have sh : ∀ z, z ≠ 0 → P.pow z (env "p") = P.pow z (env "p" + -1 * I.ext.fn "k" [env "p"]) * z ^ j := fun z z0 => by
    rw [← L.pow.pow_add_int _ _ _ z0]
    congr 1
    rw [hj]
    ring
  have y1 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).1
  have y2 := L.alg.ne_zero _ _ (h1 (env "p" + -1 * I.ext.fn "k" [env "p"])).2
  refine ⟨fun _ => 0, fun v => P.pow (-1 * env "d1" * env "d2") (I.ext.fn "k" [env "p"]) * (P.pow (env "d1" + env "e1" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) * P.pow (env "d2" + env "e2" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) *
      (P.pow (1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]) * P.pow (-1 + env "c" * v) (env "p" + -1 * I.ext.fn "k" [env "p"]))⁻¹), 0, fun v z => by ring, hasDerivAt_const _ _,
    (hφ.const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact (h1 _).1
  | exact (h1 _).2
  | exact .inr (h1 _).1
  | exact .inr (h1 _).2
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hφ H hN
     beta_reduce
     rw [sh _ Z0, sh _ Z1, sh _ A0, sh _ B0, qK]
     generalize (env "d1" + env "e1" * t) ^ j = k3 at *
     generalize (env "d2" + env "e2" * t) ^ j = k4 at *
     generalize (1 + env "c" * t) ^ j = k1 at *
     generalize (-1 + env "c" * t) ^ j = k2 at *
     generalize (-1 * env "d1" * env "d2") ^ j = k5 at *
     generalize P.pow (env "d1" + env "e1" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = z3 at *
     generalize P.pow (env "d2" + env "e2" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = z4 at *
     generalize P.pow (1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y3 at *
     generalize P.pow (-1 + env "c" * t) (env "p" + -1 * I.ext.fn "k" [env "p"]) = y4 at *
     generalize I.ln (env "h" * P.pow (env "f" + env "g" * t) (env "m")) = M at *
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     field_simp
     linear_combination -(z3 * z4 * M * N) * eK)

theorem rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.heads rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.heads], fun E _ => rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.heads rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.heads], fun E _ => rubi07_02_05Rule024LogOfLinearPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.heads : List HeadSemantics := []

theorem rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.result rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  clear hF
  simp only [rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  have key : ∀ z, P.powDefined z (env "p") → I.rootDefined z 2 ∧ P.powDefined z (env "p" + -1 * 1 * 2⁻¹) ∧
      P.pow z (env "p") = P.pow z (env "p" + -1 * 1 * 2⁻¹) * I.root z 2 := fun z h => by
    have z0 := L.pow.ne_zero _ _ h
    have hr := H _ _ h hc
    have h1 := L.root_pow _ (env "p" + -1 * 1 * 2⁻¹) hr z0
    refine ⟨hr, h1, ?_⟩
    rw [← L.pow_half _ z0, ← (L.alg.add _ _ (2⁻¹ : 𝕜) h1 (L.root_pow _ _ hr z0)).2]
    congr 1
    ring
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  obtain ⟨u1, u2, u3⟩ := key _ (by tauto : P.powDefined (env "d1" + env "e1" * t) (env "p"))
  obtain ⟨v1, v2, v3⟩ := key _ (by tauto : P.powDefined (env "d2" + env "e2" * t) (env "p"))
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (rw [u3, v3]
     ring)

theorem rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.heads rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.heads], fun E _ => rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws (.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.heads rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.heads], fun E _ => rubi07_02_05Rule017ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws (.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

end OSR.Rubi
