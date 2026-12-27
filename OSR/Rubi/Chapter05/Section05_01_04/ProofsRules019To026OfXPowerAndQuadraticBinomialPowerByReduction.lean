module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules001To023WithPowersOfLinearInArccosOrArcsin
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules024To036OfXPowerByReduction
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: integration by parts with a power of `d + e x²`

`(d + e x²)^p` is a locally constant factor times `(1 - c² x²)^p`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.result rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, d1⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := ic.quadratic_ne_zero_of_arcsin_defined he d1 (hF.mono fun v hv => by tauto)
  have H := IsInverseFunctionWeightAt.arcsin L ic he (hF.mono fun v hv => by tauto) (Y0) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "m" + 2) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have D := (H.hasDerivAt_lowering_quadratic_root (m₁ := env "m" + 1) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring)).mul_const ((env "f" * (env "m" + 2))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * I.root (env "d" + env "e" * v ^ 2) 2 * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * (env "f" * (env "m" + 2))⁻¹,
    fun v => (-1 * env "b" * env "c" * env "n" * (env "f" * (env "m" + 2))⁻¹) * (I.root (env "d" + env "e" * v ^ 2) 2 * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2)⁻¹),
    fun v => (env "m" + 2)⁻¹ * (I.root (env "d" + env "e" * v ^ 2) 2 * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2)⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.hasDerivAt_zero_root_ratio hy).const_mul _).congr_deriv (mul_zero _),
    ((H.hasDerivAt_zero_root_ratio hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X4
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X5
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule019XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.result rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, d1⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := ic.quadratic_ne_zero_of_arcsin_defined he d1 (hF.mono fun v hv => (ic.arccos_iff _).1 (by tauto))
  have H := IsInverseFunctionWeightAt.arccos L ic he (hF.mono fun v hv => by tauto) (Y0) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "m" + 2) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have D := (H.hasDerivAt_lowering_quadratic_root (m₁ := env "m" + 1) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring)).mul_const ((env "f" * (env "m" + 2))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * I.root (env "d" + env "e" * v ^ 2) 2 * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (env "f" * (env "m" + 2))⁻¹,
    fun v => ((-(-1 * env "b" * env "c" * env "n" * (env "f" * (env "m" + 2))⁻¹))) * (I.root (env "d" + env "e" * v ^ 2) 2 * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2)⁻¹),
    fun v => (env "m" + 2)⁻¹ * (I.root (env "d" + env "e" * v ^ 2) 2 * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2)⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.hasDerivAt_zero_root_ratio hy).const_mul _).congr_deriv (mul_zero _),
    ((H.hasDerivAt_zero_root_ratio hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X4
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X5
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule020XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arcsin L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "m" + 2 * env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p4 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.hasDerivAt_lowering_quadratic_exponent (m₁ := env "m" + 1) (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring) (by ring) (by ring)).mul_const ((env "f" * (env "m" + 2 * env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹,
    fun v => 2 * env "d" * env "p" * (env "m" + 2 * env "p" + 1)⁻¹,
    fun v => (-1 * env "b" * env "c" * env "n" * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X8
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.heads : List HeadSemantics := []

theorem rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.conditions rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.body rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.result rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arcsin L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "m" + 2 * env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p4 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.hasDerivAt_lowering_quadratic_exponent (m₁ := env "m" + 1) (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring) (by ring) (by ring)).mul_const ((env "f" * (env "m" + 2 * env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹,
    fun v => 2 * env "d" * env "p" * (env "m" + 2 * env "p" + 1)⁻¹,
    fun v => (-1 * env "b" * env "c" * env "n" * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X8
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.heads rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.heads], fun E _ => rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.heads rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.heads], fun E _ => rubi05_01_04Rule023XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arccos L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "m" + 2 * env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p4 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.hasDerivAt_lowering_quadratic_exponent (m₁ := env "m" + 1) (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring) (by ring) (by ring)).mul_const ((env "f" * (env "m" + 2 * env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹,
    fun v => 2 * env "d" * env "p" * (env "m" + 2 * env "p" + 1)⁻¹,
    fun v => ((-(-1 * env "b" * env "c" * env "n" * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X8
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arcsin L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "m" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 2 (by push_cast; ring : env "m" + 2 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p5 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p5
  have p6 := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := (H.hasDerivAt_raising_x_exponent (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl rfl (by ring) (by ring)).mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * (env "d" * env "f" * (env "m" + 1))⁻¹,
    fun v => env "c" ^ 2 * (env "m" + 2 * env "p" + 3) * (env "f" ^ 2 * (env "m" + 1))⁻¹,
    fun v => (-1 * env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X6 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X9
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arccos L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "m" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 2 (by push_cast; ring : env "m" + 2 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p5 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p5
  have p6 := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := (H.hasDerivAt_raising_x_exponent (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl rfl (by ring) (by ring)).mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (env "d" * env "f" * (env "m" + 1))⁻¹,
    fun v => env "c" ^ 2 * (env "m" + 2 * env "p" + 3) * (env "f" ^ 2 * (env "m" + 1))⁻¹,
    fun v => ((-(-1 * env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X6 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X8
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X9
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule026XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
