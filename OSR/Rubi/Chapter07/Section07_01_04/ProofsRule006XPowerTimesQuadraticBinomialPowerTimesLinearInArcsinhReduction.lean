module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeightedInverseFunctionFree

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: integration by parts with `(d + e x²)^p = d^p (1 + c² x²)^p`

`p` is an integer, or `d > 0`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.conditions rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.body rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.result rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he, hp, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hN
  have eQ : 1 + (env "c" * t) ^ 2 = 1 + env "c" ^ 2 * t ^ 2 := by ring
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have dA := (((ic.arcsinh _ hN).comp t hu).const_mul (env "b")).const_add (env "a")
  rw [eQ] at hr z0 dA
  have r0 := ic.root_ne_zero hr z0
  have eY : env "d" + env "e" * t ^ 2 = env "d" * (1 + env "c" ^ 2 * t ^ 2) := by
    rw [he]
    ring
  have d0 : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hy (by rw [eY, h, zero_mul])
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have q1 : ∀ s, P.powDefined (1 + env "c" ^ 2 * t ^ 2) s := fun s => L.root_pow _ _ hr z0
  obtain ⟨k1, k2⟩ := L.alg.mul_base _ _ _ hp (eY ▸ hy) (q1 (env "p"))
  rw [← eY] at k2
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 2 (by push_cast; ring : env "m" + 2 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have E0 := L.alg.ne_zero _ _ (q1 (env "p"))
  have D := (IsInverseFunctionWeightAt.hasDerivAt_monomial_pow_mul_quadratic_pow_mul_weight (W := fun v => env "a" + env "b" * I.fn .arcsinh (env "c" * v))
    (w := env "b" * env "c") (p' := env "p" + -1 * 1 * 2⁻¹) L he d0 hr z0 (dA.congr_deriv (by ring)) hx hy
    (rfl : env "m" + 1 = _) (rfl : env "m" + 2 = _) (by ring : env "p" + -1 * 1 = _) (by ring)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") *
      (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -(env "b" * env "c" * P.pow (env "d") (env "p") * (env "f" * (env "m" + 1))⁻¹),
    fun _ => -(2 * env "e" * env "p" * (env "f" ^ 2 * (env "m" + 1))⁻¹), _, fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D dA hu
    beta_reduce
    rw [k2]
    generalize P.pow (env "f" * t) (env "m") = X1 at *
    generalize P.pow (env "f" * t) (env "m" + 1) = X2 at *
    generalize P.pow (env "f" * t) (env "m" + 2) = X3 at *
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X4 at *
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X5 at *
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6 at *
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | exact q1 _
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.heads rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.heads rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule006XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
