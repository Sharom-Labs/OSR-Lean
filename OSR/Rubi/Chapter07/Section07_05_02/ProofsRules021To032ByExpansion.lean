module

public import OSR.FractionalPower.PrincipalValues.RulesWithEqualIntegrands
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules001To032
public import OSR.Toolkit.ExponentialInverseHyperbolic
public import OSR.Toolkit.LinearCombination
import OSR.Rubi.Chapter07.Section07_05_02.ProofsRules002To027 -- shake: keep (proof discovery)
import OSR.Rubi.Chapter07.Section07_05_02.ProofsRules028To032OfQuadraticBinomialAndXPowerByExpansion -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseHyperbolicSecantFunctions
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: the exponential of the inverse hyperbolic secant and cosecant

The integrand is rewritten with `exp(arccosh(1/w)) = (1 + √(1 - w) √(1 + w))/w` or
`exp(arcsinh(1/w)) = 1/w + √(1 + 1/w²)`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}


theorem rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (X : ExponentialOfInverseHyperbolicLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.conditions rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.body rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.result rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨k, hk⟩ := hc
  obtain ⟨u0, hf⟩ := ht
  obtain ⟨r1, r2⟩ := ic.arcsinh_root _ hf
  have e := X.arcsinh _ hf
  rw [inv_pow] at r1 r2 e
  have n := X.ne (I.fn .arcsinh (env "u")⁻¹)
  have n1 := L.pow.int_defined _ k n
  have n2 := pow_ne_zero 2 u0
  simp only [one_mul]
  rw [← e, hk, X.int, ← L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  rotate_right
  · ring
  all_goals tauto

theorem rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (X : ExponentialOfInverseHyperbolicLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting.conditions rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting.body rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting.result rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨k, hk⟩ := hc
  obtain ⟨hm, u0, hf⟩ := ht
  obtain ⟨r1, r2⟩ := ic.arcsinh_root _ hf
  have e := X.arcsinh _ hf
  rw [inv_pow] at r1 r2 e
  have n := X.ne (I.fn .arcsinh (env "u")⁻¹)
  have n1 := L.pow.int_defined _ k n
  have n2 := pow_ne_zero 2 u0
  simp only [one_mul]
  rw [← e, hk, X.int, ← L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  rotate_right
  · ring
  all_goals tauto

theorem rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting_holds_of_laws (L : InterpretationLaws I P) (hc' : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (S : SquareRootsOfConjugatesLaw I)
    (X : ExponentialOfInverseHyperbolicLaws I) (hz : ∀ u, I.fnDefined .arccosh u → -1 + u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting.conditions rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting.body rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting.result rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨k, hk⟩ := hc
  obtain ⟨u0, hf⟩ := ht
  have h := hc'.arcsechRootLawsAt R S u0 hf (hz _ hf)
  obtain ⟨r1, r2⟩ := X.ratio _ h.minus h.plus
  have r3 := r1.1
  have e := X.exp_arccosh_inv h u0 hf
  have n := X.ne (I.fn .arccosh (env "u")⁻¹)
  have n1 := L.pow.int_defined _ k n
  have n2 := h.plus.2
  have e2 : (env "u")⁻¹ + I.root ((1 + -env "u") * (1 + env "u")⁻¹) 2 +
      (env "u")⁻¹ * I.root ((1 + -env "u") * (1 + env "u")⁻¹) 2 = I.exp (I.fn .arccosh (env "u")⁻¹) := by
    have q0 := R.ne _ h.plus
    have q2 := R.sq _ h.plus
    rw [e, r2]
    generalize I.root (1 + -env "u") 2 = p at *
    generalize I.root (1 + env "u") 2 = q at *
    field_simp
    linear_combination -p * q2
  simp only [one_mul, neg_one_mul]
  rw [e2, hk, X.int, ← L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  rotate_right
  · ring
  all_goals tauto

theorem rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting_holds_of_laws (L : InterpretationLaws I P) (hc' : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (S : SquareRootsOfConjugatesLaw I)
    (X : ExponentialOfInverseHyperbolicLaws I) (hz : ∀ u, I.fnDefined .arccosh u → -1 + u ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting.conditions rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting.body rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting.result rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨k, hk⟩ := hc
  obtain ⟨hm, u0, hf⟩ := ht
  have h := hc'.arcsechRootLawsAt R S u0 hf (hz _ hf)
  obtain ⟨r1, r2⟩ := X.ratio _ h.minus h.plus
  have r3 := r1.1
  have e := X.exp_arccosh_inv h u0 hf
  have n := X.ne (I.fn .arccosh (env "u")⁻¹)
  have n1 := L.pow.int_defined _ k n
  have n2 := h.plus.2
  have e2 : (env "u")⁻¹ + I.root ((1 + -env "u") * (1 + env "u")⁻¹) 2 +
      (env "u")⁻¹ * I.root ((1 + -env "u") * (1 + env "u")⁻¹) 2 = I.exp (I.fn .arccosh (env "u")⁻¹) := by
    have q0 := R.ne _ h.plus
    have q2 := R.sq _ h.plus
    rw [e, r2]
    generalize I.root (1 + -env "u") 2 = p at *
    generalize I.root (1 + env "u") 2 = q at *
    field_simp
    linear_combination -p * q2
  simp only [one_mul, neg_one_mul]
  rw [e2, hk, X.int, ← L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_⟩
  rotate_right
  · ring
  all_goals tauto

theorem rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (X : ExponentialOfInverseHyperbolicLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion.conditions rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion.body rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion.result rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion] at ht ⊢
  read_rule at ht ⊢
  have hp : P.powDefined t (env "p") := by tauto
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := by tauto
  have hf : I.fnDefined .arcsinh (env "a" * P.pow t (env "p"))⁻¹ := by tauto
  obtain ⟨r1, r2⟩ := ic.arcsinh_root _ hf
  have a0 := left_ne_zero_of_mul u0
  have p0 := right_ne_zero_of_mul u0
  obtain ⟨i1, i2⟩ := L.alg.mul_int t (env "p") 2 hp
  rw [show env "p" * ((2 : ℤ) : 𝕜) = 2 * env "p" by push_cast; ring] at i1 i2
  have e1 : env "a" ^ 2 * P.pow t (2 * env "p") = (env "a" * P.pow t (env "p")) ^ 2 := by rw [i2, mul_pow]; norm_cast
  have e2 := X.arcsinh _ hf
  rw [inv_pow] at r1 r2 e2
  have s0 := pow_ne_zero 2 u0
  have s1 := s0
  rw [← e1] at s1
  simp only [one_mul, e1, e2]
  refine ⟨fun _ => 0, fun _ => (env "a")⁻¹, fun _ => 1, 0, fun v y z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · field_simp
    try ring
  all_goals tauto

theorem rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (X : ExponentialOfInverseHyperbolicLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion.conditions rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion.body rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion.result rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion] at ht ⊢
  read_rule at ht ⊢
  have hp : P.powDefined t (env "p") := by tauto
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := by tauto
  have hf : I.fnDefined .arcsinh (env "a" * P.pow t (env "p"))⁻¹ := by tauto
  have hm : P.powDefined t (env "m") := by tauto
  obtain ⟨r1, r2⟩ := ic.arcsinh_root _ hf
  have a0 := left_ne_zero_of_mul u0
  have p0 := right_ne_zero_of_mul u0
  obtain ⟨i1, i2⟩ := L.alg.mul_int t (env "p") 2 hp
  rw [show env "p" * ((2 : ℤ) : 𝕜) = 2 * env "p" by push_cast; ring] at i1 i2
  have e1 : env "a" ^ 2 * P.pow t (2 * env "p") = (env "a" * P.pow t (env "p")) ^ 2 := by rw [i2, mul_pow]; norm_cast
  have e2 := X.arcsinh _ hf
  rw [inv_pow] at r1 r2 e2
  obtain ⟨j1, j2⟩ := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow L.pow L.alg 1 (-1) 0 (env "m" + -1 * env "p") hm hp (by push_cast; ring)
  simp only [zpow_one, zpow_neg, zpow_zero, mul_one] at j2
  have s0 := pow_ne_zero 2 u0
  have s1 := s0
  rw [← e1] at s1
  simp only [one_mul, e1, e2, j2]
  refine ⟨fun _ => 0, fun _ => (env "a")⁻¹, fun _ => 1, 0, fun v y z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · field_simp
    try ring
  all_goals tauto

theorem rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (X : ExponentialOfInverseHyperbolicLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion.conditions rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion.body rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion.result rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion] at hc ht ⊢
  read_rule at hc ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have hf : I.fnDefined .arcsinh (env "c" * t)⁻¹ := by tauto
  have q0 : env "a" + env "b" * t ^ 2 ≠ 0 := by tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  have q1 : env "a" + env "b" * t ^ 2 = env "a" * (1 + (env "c" * t) ^ 2) := by linear_combination t ^ 2 * hc
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul (q1 ▸ q0)
  have q9 := mul_ne_zero t0 q0
  obtain ⟨r1, r2⟩ := ic.arcsinh_root _ hf
  have e2 := X.arcsinh _ hf
  have r3 := ic.root_ne_zero r1 r2
  have r4 := L.root_sq _ r1
  have e3 : (env "c" * t)⁻¹ ^ 2 = (env "c" ^ 2 * t ^ 2)⁻¹ := by rw [inv_pow, mul_pow]
  rw [e3] at r1 r2 r3 r4 e2
  have s0 : env "c" ^ 2 * t ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  have s1 := pow_ne_zero 2 t0
  have s2 := mul_ne_zero s1 r3
  have s3 := mul_ne_zero a0 (pow_ne_zero 2 c0)
  have q2 : 1 + (env "c" * t) ^ 2 = (env "c" * t) ^ 2 * I.root (1 + (env "c" ^ 2 * t ^ 2)⁻¹) 2 ^ 2 := by
    rw [r4]
    field_simp
    try ring
  have q3 := q0
  rw [q1, q2] at q3
  refine ⟨fun _ => 0, fun _ => (env "a" * env "c" ^ 2)⁻¹, fun _ => (env "c")⁻¹, 0, fun v y z => by simp only [one_mul]; ring, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · simp only [one_mul, mul_one, e2, q1, q2]
    clear hF
    generalize I.root (1 + (env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    field_simp
    try ring
  all_goals
    try simp only [one_mul, mul_one]
    tauto

theorem rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (X : ExponentialOfInverseHyperbolicLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion.conditions rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion.body rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion.result rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion] at hc ht ⊢
  read_rule at hc ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have hf : I.fnDefined .arcsinh (env "c" * t)⁻¹ := by tauto
  have q0 : env "a" + env "b" * t ^ 2 ≠ 0 := by tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  have q1 : env "a" + env "b" * t ^ 2 = env "a" * (1 + (env "c" * t) ^ 2) := by linear_combination t ^ 2 * hc
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul (q1 ▸ q0)
  have q9 := mul_ne_zero t0 q0
  have hm : P.powDefined (env "d" * t) (env "m") := by tauto
  have d0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)
  have j1 := L.pow.defined_of_eq_add_int (q := env "m" + -1) (-1) hm (by push_cast; ring)
  have j2 := L.pow.pow_eq_pow_mul_zpow (p := env "m") (q := env "m" + -1) (-1) (mul_ne_zero d0 t0) (by push_cast; ring)
  have j3 := L.pow.defined_of_eq_add_int (q := env "m" + -1 * 2) (-2) hm (by push_cast; ring)
  have j4 := L.pow.pow_eq_pow_mul_zpow (p := env "m") (q := env "m" + -1 * 2) (-2) (mul_ne_zero d0 t0) (by push_cast; ring)
  obtain ⟨r1, r2⟩ := ic.arcsinh_root _ hf
  have e2 := X.arcsinh _ hf
  have r3 := ic.root_ne_zero r1 r2
  have r4 := L.root_sq _ r1
  have e3 : (env "c" * t)⁻¹ ^ 2 = (env "c" ^ 2 * t ^ 2)⁻¹ := by rw [inv_pow, mul_pow]
  rw [e3] at r1 r2 r3 r4 e2
  have s0 : env "c" ^ 2 * t ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  have s1 := pow_ne_zero 2 t0
  have s2 := mul_ne_zero s1 r3
  have s3 := mul_ne_zero a0 (pow_ne_zero 2 c0)
  have q2 : 1 + (env "c" * t) ^ 2 = (env "c" * t) ^ 2 * I.root (1 + (env "c" ^ 2 * t ^ 2)⁻¹) 2 ^ 2 := by
    rw [r4]
    field_simp
    try ring
  have q3 := q0
  rw [q1, q2] at q3
  refine ⟨fun _ => 0, fun _ => env "d" ^ 2 * (env "a" * env "c" ^ 2)⁻¹, fun _ => env "d" * (env "c")⁻¹, 0, fun v y z => by simp only [one_mul]; ring, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · simp only [one_mul, mul_one, e2, q1, q2, j2, j4]
    clear hF
    generalize I.root (1 + (env "c" ^ 2 * t ^ 2)⁻¹) 2 = s at *
    generalize P.pow (env "d" * t) (env "m") = Y
    field_simp
    try ring
  all_goals
    try simp only [one_mul, mul_one]
    tauto

theorem rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc' : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (S : SquareRootsOfConjugatesLaw I) (X : ExponentialOfInverseHyperbolicLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion.conditions rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion.body rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion.result rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion] at hc ht ⊢
  read_rule at hc ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have hf : I.fnDefined .arccosh (env "c" * t)⁻¹ := by tauto
  have q0 : env "a" + env "b" * t ^ 2 ≠ 0 := by tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  have q1 : env "a" + env "b" * t ^ 2 = env "a" * (1 + -(env "c" * t) ^ 2) := by linear_combination t ^ 2 * hc
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul (q1 ▸ q0)
  have q9 := mul_ne_zero t0 q0
  have z0 : -1 + (env "c" * t)⁻¹ ≠ 0 := by
    intro h
    refine q0 ?_
    have h1 : (env "c" * t)⁻¹ = 1 := by linear_combination h
    rw [q1, inv_eq_one.1 h1]
    ring
  have h := hc'.arcsechRootLawsAt R S u0 hf z0
  have e2 := X.exp_arccosh_inv h u0 hf
  obtain ⟨i1, i2⟩ := R.inv _ h.plus
  have i3 := i1.1
  have h2 := h.plus.2
  have m1 := h.minus.1
  have n1 := R.ne _ h.minus
  have n2 := R.ne _ h.plus
  have m2 := mul_ne_zero t0 n1
  have ac := mul_ne_zero a0 c0
  have r4 := R.sq _ h.minus
  have r5 := R.sq _ h.plus
  have e1 : 1 + -1 * env "c" * t = 1 + -(env "c" * t) := by ring
  have q2 : 1 + -(env "c" * t) ^ 2 = I.root (1 + -(env "c" * t)) 2 ^ 2 * I.root (1 + env "c" * t) 2 ^ 2 := by
    rw [r4, r5]
    ring
  have q3 := q0
  rw [q1, q2] at q3
  refine ⟨fun _ => 0, fun _ => (env "a" * env "c")⁻¹, fun _ => (env "c")⁻¹, 0, fun v y z => by simp only [one_mul]; ring, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · simp only [one_mul, mul_one, e1, e2, i2, q1, q2]
    clear hF
    generalize I.root (1 + -(env "c" * t)) 2 = s at *
    generalize I.root (1 + env "c" * t) 2 = r at *
    field_simp
    try ring
  all_goals
    try simp only [one_mul, mul_one, e1]
    tauto

theorem rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc' : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (S : SquareRootsOfConjugatesLaw I) (X : ExponentialOfInverseHyperbolicLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion.conditions rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion.body rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion.result rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion] at hc ht ⊢
  read_rule at hc ht ⊢
  have u0 : env "c" * t ≠ 0 := by tauto
  have hf : I.fnDefined .arccosh (env "c" * t)⁻¹ := by tauto
  have q0 : env "a" + env "b" * t ^ 2 ≠ 0 := by tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  have q1 : env "a" + env "b" * t ^ 2 = env "a" * (1 + -(env "c" * t) ^ 2) := by linear_combination t ^ 2 * hc
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul (q1 ▸ q0)
  have q9 := mul_ne_zero t0 q0
  have hm : P.powDefined (env "d" * t) (env "m") := by tauto
  have d0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)
  have j1 := L.pow.defined_of_eq_add_int (q := env "m" + -1) (-1) hm (by push_cast; ring)
  have j2 := L.pow.pow_eq_pow_mul_zpow (p := env "m") (q := env "m" + -1) (-1) (mul_ne_zero d0 t0) (by push_cast; ring)
  have z0 : -1 + (env "c" * t)⁻¹ ≠ 0 := by
    intro h
    refine q0 ?_
    have h1 : (env "c" * t)⁻¹ = 1 := by linear_combination h
    rw [q1, inv_eq_one.1 h1]
    ring
  have h := hc'.arcsechRootLawsAt R S u0 hf z0
  have e2 := X.exp_arccosh_inv h u0 hf
  obtain ⟨i1, i2⟩ := R.inv _ h.plus
  have i3 := i1.1
  have h2 := h.plus.2
  have m1 := h.minus.1
  have n1 := R.ne _ h.minus
  have n2 := R.ne _ h.plus
  have m2 := mul_ne_zero t0 n1
  have ac := mul_ne_zero a0 c0
  have r4 := R.sq _ h.minus
  have r5 := R.sq _ h.plus
  have e1 : 1 + -1 * env "c" * t = 1 + -(env "c" * t) := by ring
  have q2 : 1 + -(env "c" * t) ^ 2 = I.root (1 + -(env "c" * t)) 2 ^ 2 * I.root (1 + env "c" * t) 2 ^ 2 := by
    rw [r4, r5]
    ring
  have q3 := q0
  rw [q1, q2] at q3
  refine ⟨fun _ => 0, fun _ => env "d" * (env "a" * env "c")⁻¹, fun _ => env "d" * (env "c")⁻¹, 0, fun v y z => by simp only [one_mul]; ring, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · simp only [one_mul, mul_one, e1, e2, i2, q1, q2, j2]
    clear hF
    generalize I.root (1 + -(env "c" * t)) 2 = s at *
    generalize I.root (1 + env "c" * t) 2 = r at *
    generalize P.pow (env "d" * t) (env "m") = Y
    field_simp
    try ring
  all_goals
    try simp only [one_mul, mul_one, e1]
    tauto

theorem rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion.heads rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion.heads], fun E _ => rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)⟩

theorem rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion.heads rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion.heads], fun E _ => rubi07_05_02Rule021ExpOfArccschOfXPowerExpansion_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)⟩

theorem rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.heads rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.heads], fun E _ => rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)⟩

theorem rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.heads rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.heads], fun E _ => rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)⟩

/-- For every constant `u ≠ 0`, also with `1/u` on the cut of `arcsinh`. -/
theorem rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.heads rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting .complex := by
  refine holdsForAllExponentsWithHeads_of_same_integrand ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting.heads]) fun E _ env hc v hF => ?_
  have K := (InterpretationLaws.complexWithHeads E).pow
  simp [rubi07_05_02Rule023ExpOfArccschOfFunctionRewriting, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, PrincipalDomain.complex, ConditionHoldsWithPrincipalValues] at hc hF ⊢
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by simp)
  have e := exp_mul_arcsinh_complex (env "u")⁻¹ (env "n")
  simp only [K.pow_two, K.pow_neg_one, ← inv_pow] at hF ⊢
  exact ⟨⟨⟨hF, pow_ne_zero 2 hF, h2⟩, e.1⟩, e.2⟩

theorem rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion.heads rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion.heads], fun E _ => rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)⟩

theorem rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion.heads rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion.heads], fun E _ => rubi07_05_02Rule026XPowerTimesExpOfArccschOfXPowerExpansion_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)⟩

theorem rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting.heads rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting.heads], fun E _ => rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)⟩

theorem rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting.heads rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting.heads], fun E _ => rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)⟩

/-- For every constant `u ≠ 0`, also with `1/u` on the cut of `arcsinh`. -/
theorem rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting.heads rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting .complex := by
  refine holdsForAllExponentsWithHeads_of_same_integrand ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting.heads]) fun E _ env hc v hF => ?_
  have K := (InterpretationLaws.complexWithHeads E).pow
  simp [rubi07_05_02Rule028XPowerTimesExpOfArccschOfFunctionRewriting, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, PrincipalDomain.complex, ConditionHoldsWithPrincipalValues] at hc hF ⊢
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by simp)
  have e := exp_mul_arcsinh_complex (env "u")⁻¹ (env "n")
  simp only [K.pow_two, K.pow_neg_one, ← inv_pow] at hF ⊢
  exact ⟨⟨hF.1, ⟨hF.2, pow_ne_zero 2 hF.2, h2⟩, e.1⟩, .inl e.2⟩

theorem rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion.heads rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion.heads], fun E _ => rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)⟩

theorem rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion.heads rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion.heads], fun E _ => rubi07_05_02Rule030ExpOfArccschOverQuadraticBinomialExpansion_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)⟩

theorem rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion.heads rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion.heads], fun E _ => rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)⟩

theorem rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion.heads rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion.heads], fun E _ => rubi07_05_02Rule032XPowerTimesExpOfArccschOverQuadraticBinomialExpansion_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)⟩

theorem rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion.heads rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion.heads], fun E _ => rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E) (.real E) (.real E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)⟩

theorem rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion.heads rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion.heads], fun E _ => rubi07_05_02Rule029ExpOfArcsechOverQuadraticBinomialExpansion_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)⟩

theorem rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion.heads rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion.heads], fun E _ => rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E) (.real E) (.real E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)⟩

theorem rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion.heads rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion.heads], fun E _ => rubi07_05_02Rule031XPowerTimesExpOfArcsechOverQuadraticBinomialExpansion_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)⟩

theorem rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting.heads rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting.heads], fun E _ => rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E) (neg_one_add_ne_zero_of_arccosh_defined_complex E)⟩

/-- `rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting` for `u ≠ -1`: `arccosh(-1) = π i` has a value, but the result divides by `1 + u`. -/
def rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingAwayFromMinusOne : CalculusRule := { rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting with
  id := "integration.rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingAwayFromMinusOne"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:20"
  conditions := [.int (.var "n"), .ne (.var "u") (.int (-1))] }

/-- The heads `rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingAwayFromMinusOne` uses. -/
noncomputable def rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingAwayFromMinusOne.heads : List HeadSemantics := []

theorem rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingAwayFromMinusOne_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingAwayFromMinusOne.heads rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingAwayFromMinusOne .complex := by
  refine holdsForAllExponentsWithHeads_of_same_integrand ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingAwayFromMinusOne.heads]) fun E _ env hc v hF => ?_
  have K := (InterpretationLaws.complexWithHeads E).pow
  simp [rubi07_05_02Rule022ExpOfArcsechOfFunctionRewritingAwayFromMinusOne, rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, PrincipalDomain.complex, ConditionHoldsWithPrincipalValues] at hc hF ⊢
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by simp)
  have h1 : 1 + env "u" ≠ 0 := fun h => hc.2 (by linear_combination h)
  have e := exp_mul_arcsech_complex (env "n") hF h1
  simp only [K.pow_neg_one]
  exact ⟨⟨⟨hF, h1, h2⟩, e.1⟩, e.2⟩

/-- At `u = -1` the integrand has a value, and the result divides by zero. -/
theorem rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting_not_holds_complex : ¬CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting.heads rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := (InterpretationLaws.complexWithHeads E).pow
  have h0 : (FieldInterpretation.complex.withHeadInterpretation E).toInt? (0 : ℂ) = some 0 :=
    (FieldInterpretation.toInt?_eq _ _ _).2 (by simp)
  have hp : ∀ v : ℂ, v ≠ 0 → (PowerExtension.complexWithHeads E).powDefined v 0 := fun v hv => by simpa using K.int_defined v 0 hv
  have := ((h.2 E hE).2.2 (fun s => if s = "u" then -1 else 0)
    (by simp [rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, h0]) 1
    ((eventually_ne_nhds one_ne_zero).mono fun v hv => by
      simp [rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
        HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, PrincipalDomain.complex, undefinedAtZerosOf,
        undefinedOnBranchCutsOf, hp v hv])).1 _ (List.mem_singleton.2 rfl)
  have := this.self_of_nhds
  simp [rubi07_05_02Rule022ExpOfArcsechOfFunctionRewriting, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
        HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, PrincipalDomain.complex] at this

theorem rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting.heads rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting.heads], fun E _ => rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E) (neg_one_add_ne_zero_of_arccosh_defined_complex E)⟩

/-- `rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting` for `u ≠ -1`: `arccosh(-1) = π i` has a value, but the result divides by `1 + u`. -/
def rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingAwayFromMinusOne : CalculusRule := { rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting with
  id := "integration.rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingAwayFromMinusOne"
  legacyId := some "rubi:7 Inverse hyperbolic functions/7.5 Inverse hyperbolic secant/7.5.2 Miscellaneous inverse hyperbolic secant:25"
  conditions := [.int (.var "n"), .ne (.var "u") (.int (-1))] }

/-- The heads `rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingAwayFromMinusOne` uses. -/
noncomputable def rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingAwayFromMinusOne.heads : List HeadSemantics := []

theorem rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingAwayFromMinusOne_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingAwayFromMinusOne.heads rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingAwayFromMinusOne .complex := by
  refine holdsForAllExponentsWithHeads_of_same_integrand ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingAwayFromMinusOne.heads]) fun E _ env hc v hF => ?_
  have K := (InterpretationLaws.complexWithHeads E).pow
  simp [rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewritingAwayFromMinusOne, rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, PrincipalDomain.complex, ConditionHoldsWithPrincipalValues] at hc hF ⊢
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by simp)
  have h1 : 1 + env "u" ≠ 0 := fun h => hc.2 (by linear_combination h)
  have e := exp_mul_arcsech_complex (env "n") hF.2 h1
  simp only [K.pow_neg_one]
  exact ⟨⟨hF.1, ⟨hF.2, h1, h2⟩, e.1⟩, .inl e.2⟩

/-- At `u = -1` the integrand has a value, and the result divides by zero. -/
theorem rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting_not_holds_complex : ¬CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting.heads rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have K := (InterpretationLaws.complexWithHeads E).pow
  have h0 : (FieldInterpretation.complex.withHeadInterpretation E).toInt? (0 : ℂ) = some 0 :=
    (FieldInterpretation.toInt?_eq _ _ _).2 (by simp)
  have hp : ∀ v : ℂ, v ≠ 0 → (PowerExtension.complexWithHeads E).powDefined v 0 := fun v hv => by simpa using K.int_defined v 0 hv
  have := ((h.2 E hE).2.2 (fun s => if s = "u" then -1 else 0)
    (by simp [rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, h0]) 1
    ((eventually_ne_nhds one_ne_zero).mono fun v hv => by
      simp [rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
        HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, PrincipalDomain.complex, undefinedAtZerosOf,
        undefinedOnBranchCutsOf, hp v hv])).1 _ (List.mem_singleton.2 rfl)
  have := this.self_of_nhds
  simp [rubi07_05_02Rule027XPowerTimesExpOfArcsechOfFunctionRewriting, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
        HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, PrincipalDomain.complex] at this

end OSR.Rubi
