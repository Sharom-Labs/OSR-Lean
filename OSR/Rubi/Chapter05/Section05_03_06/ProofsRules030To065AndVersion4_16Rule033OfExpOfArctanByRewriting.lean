module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules043To056OfExpOfArccot
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules058To071OfExpOfArccotAndPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules072To077AndVersion4_16Rule033WithExpOfArccotOrArccothOfLinear
public import OSR.Toolkit.LocallyConstantScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Rubi section 5.3.6: factors with an integer part of the exponent, or with two conjugate factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

private theorem Section05_03_06.mul_inv_cancel_three_factors {𝕜 : Type} [Field 𝕜] {x y z w u e : 𝕜} (hx : x ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    0 + x * y * (z * w)⁻¹ * (u * x⁻¹ * z * w * e) = u * y * e := by field_simp; ring

theorem rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting.conditions rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting.body rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting.result rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨k, hk⟩, dz⟩ := hc
  obtain ⟨⟨hu, hU⟩, w0, hA⟩ := ht
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have U0 := L.pow.ne_zero _ _ hU
  have e1 : env "c" + env "d" * t = env "d" * (t * (1 + env "c" * (env "d" * t)⁻¹)) := by
    field_simp
    ring
  have Z0 : 1 + env "c" * (env "d" * t)⁻¹ ≠ 0 := fun h => U0 (by rw [e1, h]; ring)
  have h1 := zpow_ne_zero k dz
  have h2 := zpow_ne_zero k t0
  have h3 := zpow_ne_zero k Z0
  simp only [hk, L.pow.pow_int] at hU ⊢
  have dx := L.pow.int_defined t (k) t0
  have dZ := L.pow.int_defined _ k Z0
  have dd := L.pow.int_defined _ k dz
  refine ⟨fun _ => 0, fun _ => env "d" ^ k, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨⟨hu, dx⟩, mul_ne_zero dz t0, dZ⟩, w0, hA⟩, dd, ?_⟩
  rw [e1, zero_add]
  simp only [mul_zpow]
  ring

theorem rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting.heads rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting.heads], fun E _ => rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting.heads rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting.heads], fun E _ => rubi05_03_06Rule050FunctionTimesLinearPowerTimesExpOfArccotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.conditions rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.body rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.result rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hd, k, hk⟩ := hc
  obtain ⟨⟨hu, hU⟩, w0, hA⟩ := ht
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have U0 := L.pow.ne_zero _ _ hU
  have dz : env "d" ≠ 0 := by
    rw [hd]
    refine mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0)) fun h => U0 ?_
    rw [hd, h]; ring
  have e1 : env "c" + env "d" * t ^ 2 = env "d" * (t * t * (1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹)) := by
    rw [hd]
    field_simp
    ring
  have Z0 : 1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹ ≠ 0 := fun h => U0 (by rw [e1, h]; ring)
  have h1 := zpow_ne_zero k dz
  have h2 := zpow_ne_zero k t0
  have h3 := zpow_ne_zero k Z0
  have e2 : (2 : 𝕜) * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  simp only [hk, e2, L.pow.pow_int] at hU ⊢
  have dx := L.pow.int_defined t (2 * k) t0
  have dZ := L.pow.int_defined _ k Z0
  have dd := L.pow.int_defined _ k dz
  refine ⟨fun _ => 0, fun _ => env "d" ^ k, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨⟨hu, .inr dx⟩, mul_ne_zero (pow_ne_zero 2 a0) (pow_ne_zero 2 t0), dZ⟩, w0, hA⟩, dd, ?_⟩
  rw [e1, zero_add]
  simp only [mul_zpow, two_mul, zpow_add₀ t0]
  ring

theorem rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.heads rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.heads], fun E _ => rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.heads rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.heads], fun E _ => rubi05_03_06Rule065FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_integrand_splits {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    PowerOfProductSplits I P rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.conditions
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "c") := by
  intro env hcs c1 c0 y hu
  have h1 := (hcs.conditionHolds_of_mem 1 rfl).2.2
  read_values at c1 c0 hu h1 ⊢
  split_bases L

theorem rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (S : PowerOfProductSplitLaws P) {G : Expr}
    (hG : EqualValuesAwayFromCut P S rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.body G (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2))
      (.pow (.var "x") (.int 2))))) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.conditions G rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.result rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.integrals :=
  S.rewriting_holds_of_split_powers L (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p") "k" []
    (by decide) (by decide) (by decide) hG (S.term_continuousIn L (by decide))
    (rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_integrand_splits L)

theorem rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads], fun E _ =>
    rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (.ofMonomial (.realWithHeads E) (.realWithHeads E) (powDefined_of_ln_defined_realWithHeads E))
      (equalValuesAwayFromCut_monomial _ _ _ _ _)⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_off_cut_of_powerOfProductSplits (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))))
      (.var "c")
      (.var "p")
    (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads]) (fun E => rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_integrand_splits (InterpretationLaws.complexWithHeads E))
    fun E => rubi05_03_06Rule031FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (equalValuesAwayFromCut_complex E _ _)

/-- Off the cut of the factors `1 - i a x` and `1 + i a x`, over ℂ. -/
theorem rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have hN := hF.mono fun v hv => hv.2
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule030FunctionTimesQuadraticBinomialPowerTimesExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hN ⊢
  read_rule at hc ht hN ⊢
  obtain ⟨⟨⟨hu, hU⟩, _⟩, hsz⟩ := ht
  obtain ⟨hk, hd, hc0⟩ := hc
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hsz
  replace X := X (env "n") _ rfl
  have eA : ∀ v : ℂ, 1 + -1 * Complex.I * env "a" * v = 1 + -(Complex.I * (env "a" * v)) := fun v => by ring
  have eB : ∀ v : ℂ, 1 + Complex.I * env "a" * v = 1 + Complex.I * (env "a" * v) := fun v => by ring
  have eZ : ∀ v : ℂ, 1 + env "a" ^ 2 * v ^ 2 = 1 + (env "a" * v) ^ 2 := fun v => by ring
  simp only [hi, eA, eB, eZ]
  have hZ : ∀ v : ℂ, HasDerivAt (fun v => 1 + (env "a" * v) ^ 2) (2 * env "a" ^ 2 * v) v := fun v =>
    (hasDerivAt_const_add_mul_sq 1 (env "a" ^ 2) v).congr_of_eventuallyEq (.of_forall fun v => by ring)
  obtain ⟨kd, j, hj⟩ := hk
  generalize (complexAwayFromLogCut E).ext.fn "k" [env "p"] = K at *
  subst hj
  have z0 := Complex.slitPlane_ne_zero hsz
  have U0 := L.pow.ne_zero _ _ hU
  have sZ := HasLogarithmicDerivativeAt.of_deriv (hZ t) z0
  have eU : ∀ v, env "c" + env "d" * v ^ 2 = env "c" * (1 + (env "a" * v) ^ 2) := fun v => by rw [hd]; ring
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v ^ 2) _ t := ((HasLogarithmicDerivativeAt.const hc0 t).mul sZ).congr (.of_forall eU)
  obtain ⟨dU, pU⟩ := L.pow_exponent_split (u := env "c" + env "d" * t ^ 2) (p := env "p") (k := j) rfl hU
  obtain ⟨-, pZ⟩ := L.pow_exponent_split (u := 1 + (env "a" * t) ^ 2) (p := env "p") (k := j) rfl (C.prod _).1
  have dφ := (L.hasDerivAt_pow_div_pow_eq_zero sU sZ dU (C.prod (env "p" + -1 * (j : ℂ))).1 (by ring)).const_mul (env "c" ^ j)
  rw [mul_zero] at dφ
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := env "p" + Complex.I * env "n" * 2⁻¹)
    (s := env "p" + -1 * Complex.I * env "n" * 2⁻¹) (by ring) (by ring)
  have cj := zpow_ne_zero j hc0
  have zj := zpow_ne_zero j z0
  have dc := L.pow.int_defined _ j hc0
  refine ⟨fun _ => 0, fun v => (powerAwayFromLogCut E).pow (env "c") j * (powerAwayFromLogCut E).pow (env "c" + env "d" * v ^ 2) (env "p" + -1 * (j : ℂ)) *
    ((powerAwayFromLogCut E).pow (1 + -(Complex.I * (env "a" * v))) (env "p" + -1 * (j : ℂ)) * (powerAwayFromLogCut E).pow (1 + Complex.I * (env "a" * v)) (env "p" + -1 * (j : ℂ)))⁻¹, 0,
    fun v z => by ring, hasDerivAt_const _ _, dφ.congr_of_eventuallyEq (hN.mono fun v hv => ?_), ?_, ?_, ?_⟩
  · simp only [((conjugatePowers_arctan E hv).1.prod _).2, L.pow.pow_int]
    ring
  · simp [hu, hi', C.left, C.right]
  · have dU' := dU
    rw [neg_one_mul] at dU'
    simp [dc, dU', kd, hi', C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _)]
  · rw [mul_assoc ((complexAwayFromLogCut E).ext.fn "u" [t]) ((powerAwayFromLogCut E).pow (1 + -(Complex.I * (env "a" * t))) _), ← e1]
    beta_reduce
    rw [← (C.prod _).2, L.pow.pow_int, pU, pZ, X]
    have zp := L.pow_ne (C.prod (env "p" + -1 * (j : ℂ))).1
    rw [eU t, mul_zpow]
    generalize (powerAwayFromLogCut E).pow (env "c" * _) _ = y
    generalize (powerAwayFromLogCut E).pow (1 + (env "a" * t) ^ 2) (env "p" + -1 * (j : ℂ)) = z at *
    generalize (1 + (env "a" * t) ^ 2) ^ j = w at *
    generalize (powerAwayFromLogCut E).pow _ _ * ((powerAwayFromLogCut E).pow _ _)⁻¹ = e
    field_simp
    ring

/-- Off the cuts of `x` and of the factors `1 - i a x` and `1 + i a x`, over ℂ. -/
theorem rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_cons_of_deriv (branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun env hc t hF => ⟨fun _ => 1, .of_forall fun v => by
      read_rule
      exact ⟨hasDerivAt_id' v, one_ne_zero⟩⟩) fun E hE env hc t hF => ?_
  have hN := hF.mono fun v hv => hv.2
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hN ⊢
  read_rule at hc ht hN ⊢
  obtain ⟨⟨⟨hu, q0, hU⟩, _⟩, hsx, hsz⟩ := ht
  have hd := hc
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hsz
  replace X := X (env "n") _ rfl
  have eA : ∀ v : ℂ, 1 + -1 * Complex.I * env "a" * v = 1 + -(Complex.I * (env "a" * v)) := fun v => by ring
  have eB : ∀ v : ℂ, 1 + Complex.I * env "a" * v = 1 + Complex.I * (env "a" * v) := fun v => by ring
  have eZ : ∀ v : ℂ, 1 + env "a" ^ 2 * v ^ 2 = 1 + (env "a" * v) ^ 2 := fun v => by ring
  simp only [hi, eA, eB, eZ]
  have hZ : ∀ v : ℂ, HasDerivAt (fun v => 1 + (env "a" * v) ^ 2) (2 * env "a" ^ 2 * v) v := fun v =>
    (hasDerivAt_const_add_mul_sq 1 (env "a" ^ 2) v).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd, h]; ring)
  have sX := hasLogarithmicDerivativeAt_id t0
  have sZ := HasLogarithmicDerivativeAt.of_deriv (hZ t) (Complex.slitPlane_ne_zero hsz)
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd]
      field_simp
      ring)
  have dX : ∀ q, (powerAwayFromLogCut E).powDefined t q := fun q => .inl hsx
  have X0 := L.pow_ne (dX (2 * env "p"))
  have Z0 := L.pow_ne (C.prod (env "p")).1
  have dφ := L.hasDerivAt_pow_mul_pow_div_pow_eq_zero sX sU sZ (dX (2 * env "p")) hU (C.prod (env "p")).1 (by ring)
  have e1 := C.pow_product_mul_quotient_eq_div_right_pow L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := Complex.I * env "n" * 2⁻¹ + env "p") (s := Complex.I * env "n") (by ring) (by ring)
  refine ⟨fun _ => 0, _, 0, fun v z => by rw [zero_add], hasDerivAt_const _ _, dφ, ?_, ?_, ?_⟩
  · simp [hu, hi', dX, X0, C.left, C.right, (C.prod _).1, L.pow_ne (C.right _)]
  · simp [q0, hU, dX, (C.prod _).1, Z0]
  · rw [X]
    have Y0 := L.pow_ne (C.right (Complex.I * env "n"))
    generalize (powerAwayFromLogCut E).pow t _ = x at *
    generalize (powerAwayFromLogCut E).pow (1 + (env "a" * t) ^ 2) (env "p") = z at *
    generalize (powerAwayFromLogCut E).pow (1 + (env "a" * t) ^ 2) _ = z2 at *
    generalize (powerAwayFromLogCut E).pow (_ + _ * _) _ = y
    generalize (powerAwayFromLogCut E).pow _ _ * ((powerAwayFromLogCut E).pow _ _)⁻¹ = e at *
    generalize (powerAwayFromLogCut E).pow _ _ = w at *
    rw [zero_add, show e = z⁻¹ * (z * e) by field_simp, e1]
    field_simp

/-- Off the cuts of `x` and of the factors `1 - i a x` and `1 + i a x`, over ℂ. -/
theorem rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_cons_of_deriv (branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun env hc t hF => ⟨fun _ => 1, .of_forall fun v => by
      read_rule
      exact ⟨hasDerivAt_id' v, one_ne_zero⟩⟩) fun E hE env hc t hF => ?_
  have hN := hF.mono fun v hv => hv.2
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  simp only [rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hN ⊢
  read_rule at hc ht hN ⊢
  obtain ⟨⟨⟨hu, q0, hU⟩, hA⟩, hsx, hsz⟩ := ht
  have hd := hc
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hsz
  replace X := X (env "n") _ rfl
  have eA : ∀ v : ℂ, 1 + -1 * Complex.I * env "a" * v = 1 + -(Complex.I * (env "a" * v)) := fun v => by ring
  have eB : ∀ v : ℂ, 1 + Complex.I * env "a" * v = 1 + Complex.I * (env "a" * v) := fun v => by ring
  have eZ : ∀ v : ℂ, 1 + env "a" ^ 2 * v ^ 2 = 1 + (env "a" * v) ^ 2 := fun v => by ring
  simp only [hi, eA, eB, eZ]
  have hZ : ∀ v : ℂ, HasDerivAt (fun v => 1 + (env "a" * v) ^ 2) (2 * env "a" ^ 2 * v) v := fun v =>
    (hasDerivAt_const_add_mul_sq 1 (env "a" ^ 2) v).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd, h]; ring)
  have sX := hasLogarithmicDerivativeAt_id t0
  have sZ := HasLogarithmicDerivativeAt.of_deriv (hZ t) (Complex.slitPlane_ne_zero hsz)
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd]
      field_simp
      ring)
  have dX : ∀ q, (powerAwayFromLogCut E).powDefined t q := fun q => .inl hsx
  have X0 := L.pow_ne (dX (2 * env "p"))
  have Z0 := L.pow_ne (C.prod (env "p")).1
  have dφ := L.hasDerivAt_pow_mul_pow_div_pow_eq_zero sX sU sZ (dX (2 * env "p")) hU (C.prod (env "p")).1 (by ring)
  refine ⟨fun _ => 0, fun v => (powerAwayFromLogCut E).pow v (2 * env "p") * (powerAwayFromLogCut E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") *
    ((powerAwayFromLogCut E).pow (1 + -(Complex.I * (env "a" * v))) (env "p") * (powerAwayFromLogCut E).pow (1 + Complex.I * (env "a" * v)) (env "p"))⁻¹, 0,
    fun v z => by ring, hasDerivAt_const _ _, dφ.congr_of_eventuallyEq (hN.mono fun v hv => ?_), ?_, ?_, ?_⟩
  · simp only [((conjugatePowers_arctan E hv.2).1.prod _).2]
  · simp [hu, hi', dX, X0, C.left, C.right, hA]
  · simp [q0, hU, hi', dX, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _)]
  · have h1 := L.pow_ne (C.left (env "p"))
    have h2 := L.pow_ne (C.right (env "p"))
    exact Section05_03_06.mul_inv_cancel_three_factors X0 h1 h2

/-- Off the cut of the factors `1 - i/(a x)` and `1 + i/(a x)`, over ℂ. -/
theorem rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun E => branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => by
      refine ⟨fun v => -(2 * (env "a" ^ 2)⁻¹ * (v ^ 3)⁻¹), hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨hu, q0, hU⟩, hA⟩ := hv
      have v0 : v ≠ 0 := fun h => q0 (by rw [h]; ring)
      have a0 := hc.2.2.2
      exact ⟨mul_ne_zero a0 v0, (hasDerivAt_const_add_div_sq 1 (env "a" ^ 2)⁻¹ v0).congr_of_eventuallyEq (.of_forall fun v => by
        simp only [mul_inv, mul_pow, inv_pow]), neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero
          (inv_ne_zero (pow_ne_zero 2 a0))) (inv_ne_zero (pow_ne_zero 3 v0)))⟩) fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads) (by simp [rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting, forall_eq] at hc ht ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at ht
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, q0, hU⟩, hA⟩, hsz⟩ := ht
  obtain ⟨hd, hp, hc0, a0⟩ := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have C0 := (conjugatePowers_arctan E hsz).1
  have C : ConjugatePowers (PowerExtension.complexWithHeads E) (1 + -(Complex.I * (env "a" * t)⁻¹)) (1 + Complex.I * (env "a" * t)⁻¹)
    (1 + (env "a" * t)⁻¹ ^ 2) := ⟨C0.base, C0.left, C0.right, C0.prod⟩
  have eA : 1 + -1 * Complex.I * (env "a" * t)⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by ring
  obtain ⟨d1, d2, e2⟩ := L.pow_const_mul_eq_mul_pow (PowerIdentities.complexWithHeads E) (V := 1 + (env "a" * t)⁻¹ ^ 2) hp hc0 (by
    have h : env "c" = env "a" ^ 2 * env "d" := by linear_combination hd
    rw [h]
    field_simp) hU
  simp only [hi, eA]
  refine ⟨fun _ => 0, fun _ => (PowerExtension.complexWithHeads E).pow (env "c") (env "p"), 0, fun v z => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, hu, hi', a0, t0, hA, C.left, C.right]
  · simp [d1]
  · rw [e2, (C.prod _).2]
    ring

end OSR.Rubi
