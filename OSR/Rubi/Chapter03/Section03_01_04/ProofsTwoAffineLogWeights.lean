module

public import OSR.Rubi.Chapter03.Section03_01_04.ProofsRules030To032OfPowerOfLinearInLogOfXPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmParts

@[expose] public noncomputable section

/-! # Two balanced affine weights beside an arbitrary logarithm power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def balancedAffineOrders : Condition :=
  .eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0)

def balancedAffineDivisor : Condition :=
  .ne (.app2 .mul (.app2 .add (.var "q") (.int 1))
    (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)

def rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders : CalculusRule :=
  { rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate with
    id := "integration.rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders"
    legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:22"
    offCutComplex := []
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0),
    .ne (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0)] }

def rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnMovingChart : CalculusRule :=
  { rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders with
    id := "integration.rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnMovingChart"
    legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:22"
    offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0),
    .ne (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0),
    .ne (.var "n") (.int 0)] }

def rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnStationaryChart : CalculusRule :=
  { rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders with
    id := "integration.rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnStationaryChart"
    legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:22"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0),
    .ne (.app2 .mul (.app2 .add (.var "q") (.int 1)) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int 0),
    .eq (.var "n") (.int 0)] }

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

private theorem two_affine_log_weights_holds_of_laws (I : FieldInterpretation K) (P : PowerExtension I) (D : PowerDerivativeLaws I P)
    (cs : List Condition)
    (hc : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
      env "m" + env "q" + 2 = 0 ∧ env "q" + 1 ≠ 0 ∧ env "e" * env "f" + -(env "d" * env "g") ≠ 0)
    (hl : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t,
      P.powDefined t (env "n") → I.lnDefined (env "c" * P.pow t (env "n")) →
      HasDerivAt (fun v => env "a" + env "b" * I.ln (env "c" * P.pow v (env "n"))) (env "b" * (env "n" * t⁻¹)) t) :
    ReductionHoldsForAllExponents I P "x" cs rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders.body rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders.result rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders.integrals := by
  intro env hcs t hF
  have ⟨he1, hn2, hn3⟩ := hc env hcs
  have hL := hl env hcs t
  clear hc hl hcs
  simp [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders, rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [D.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  have hba0 := D.ne_zero _ _ hba.self_of_nhds
  have hbb0 := D.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := D.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := D.ne_zero _ _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (m + 1) :=
    hba.mono fun x h => D.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hbb.mono fun x h => D.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + (-1)) :=
    hbe.mono fun x h => D.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ P.powDefined x (-1) := by
    exact hbc.mono fun x hx => Or.inl (D.ne_zero _ _ hx)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((D.hasDerivAt_comp_div (f := fun v => f + g * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (D.hasDerivAt_comp_div (f := fun v => d + e * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (D.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow v n)) hbe.self_of_nhds
    (hL hbc.self_of_nhds hbd.self_of_nhds))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = P.pow (a + b * I.ln (c * P.pow t n))
    p / (a + b * I.ln (c * P.pow t n)) ^ 1 := by
    rw [D.pow_eq_pow_mul_of_eq_add_nat hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (f + g * t) (m + 1) = P.pow (f + g * t) m * (f + g * t) ^ 1 :=
    D.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    D.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (f + g * t) (m + 1) = W3 at *
  generalize P.pow (d + e * t) (q + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f + g * t) m = W5 at *
  generalize P.pow (d + e * t) q = W6 at *
  generalize P.pow t n = W7 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz5 : a + b * ln1 = z5 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz5
  grind

theorem rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders_holds_real : rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders.HoldsForAllExponents .real :=
  two_affine_log_weights_holds_of_laws _ _ PowerDerivativeLaws.real _
    (by intro env hc; simpa [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders, balancedAffineOrders, balancedAffineDivisor,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc)
    (fun _ _ _ => deriv_add_ln_pow PowerDerivativeLaws.real LogDerivativeLaws.real _ _)

def rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnMovingChart.heads : List HeadSemantics := []

theorem rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnMovingChart_holds_complex : rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnMovingChart.HoldsForAllExponentsWithHeads rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnMovingChart.heads .complex :=
  .of_off_all_cuts (by decide) <|
    holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnMovingChart.heads])
      (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ =>
        two_affine_log_weights_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow _
          (by
            intro env hc
            have ha := hc _ (List.mem_cons_self ..)
            have hb := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            simpa [balancedAffineOrders, balancedAffineDivisor, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using And.intro ha hb)
          (fun _ _ _ => deriv_add_ln_pow (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) _ _)

theorem rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnStationaryChart_holds_complex : rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnStationaryChart.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    two_affine_log_weights_holds_of_laws _ _ PowerDerivativeLaws.complex _
      (by
        intro env hc
        have ha := hc _ (List.mem_cons_self ..)
        have hb := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        simpa [balancedAffineOrders, balancedAffineDivisor, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using And.intro ha hb)
      (by
        intro env hc t _ _
        have hz : env "n" = 0 := by
          simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        simpa [hz, PowerExtension.complex, Complex.cpow_zero] using
          hasDerivAt_const t (env "a" + env "b" * FieldInterpretation.complex.ln (env "c")))

/-- Nonintegral orders `m=−3/2`, `q=p=−1/2`, and zero slope `g`. -/
def twoAffineLogWeightSample {K : Type} [Field K] (n c : K) (s : String) : K :=
  if s = "m" then -(3/2) else if s = "q" ∨ s = "p" then -(1/2) else
  if s = "n" then n else if s = "c" then c else if s = "b" ∨ s = "g" then 0 else 1

theorem rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders_instance_real :
    (∀ c ∈ rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders.conditions, ConditionHoldsWithPowers .real .real (twoAffineLogWeightSample 0 (1)) c) ∧
    ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update (twoAffineLogWeightSample 0 (1)) "x" v) rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders, balancedAffineOrders, balancedAffineDivisor,
      twoAffineLogWeightSample, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real]
  · have hX : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds zero_lt_one
    filter_upwards [hX] with v hv
    have hV := add_pos zero_lt_one hv
    norm_num [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders, rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, twoAffineLogWeightSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_zero, hv, hV]

theorem rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnMovingChart_instance_complex :
    (∀ c ∈ rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnMovingChart.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex (twoAffineLogWeightSample 1 (1)) c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnMovingChart.varyingVariables (Function.update (twoAffineLogWeightSample 1 (1)) "x" v) (undefinedOnBranchCutsOf rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnMovingChart.body rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnMovingChart.offCutComplex) := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnMovingChart, rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders, balancedAffineOrders, balancedAffineDivisor,
      twoAffineLogWeightSample, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex]
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hY : ∀ᶠ v : ℂ in 𝓝 1, 1+v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1+v) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hX, hY] with v hv hV
    norm_num [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnMovingChart, rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders, rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, twoAffineLogWeightSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_zero, Complex.cpow_one, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, undefinedOnBranchCutsOf, Complex.slitPlane_ne_zero hv, hv, hV]

theorem rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnStationaryChart_instance_complex :
    (∀ c ∈ rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnStationaryChart.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex (twoAffineLogWeightSample 0 (-1)) c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnStationaryChart.varyingVariables (Function.update (twoAffineLogWeightSample 0 (-1)) "x" v) rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnStationaryChart.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnStationaryChart, rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders, balancedAffineOrders, balancedAffineDivisor,
      twoAffineLogWeightSample, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex]
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hY : ∀ᶠ v : ℂ in 𝓝 1, 1+v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1+v) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hX, hY] with v hv hV
    norm_num [rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrdersOnStationaryChart, rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionWithBalancedOrders, rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, twoAffineLogWeightSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_zero, Complex.cpow_one, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, undefinedOnBranchCutsOf, Complex.slitPlane_ne_zero hv, hv, hV]

end OSR.Rubi
