module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.OffLogLaws

@[expose] public noncomputable section

/-! # Integration by parts with a balanced pair of logarithm powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders : CalculusRule :=
  { rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction with
    id := "integration.rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders"
    legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:14"
    offCutComplex := []
    conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0), .ne (.var "m") (.int (-1)), .ne (.var "g") (.int 0)] }

def rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart : CalculusRule :=
  { rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders with
    id := "integration.rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart"
    legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:14"
    offCutComplex := [(.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))]
    conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0), .ne (.var "m") (.int (-1)), .ne (.var "g") (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0), .ne (.var "n") (.int 0)] }

def rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart.heads : List HeadSemantics := []

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem balanced_log_reduction_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) (cs : List Condition)
    (hc' : ∀ env, AllConditionsHold I P env cs →
      env "n" + env "mn" = 0 ∧ env "m" ≠ -1 ∧ env "g" ≠ 0) :
    ReductionHoldsForAllExponents I P "x" cs rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders.body rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders.result rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders) rfl (by decide) fun env hc x hF => ?_
  have hOrder := hc' env hc
  clear hc hc'
  simp only [rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders, rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, IsDifferentiableTerm] at hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "A" = A, env "B" = B, env "e" = e,
      env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "d" = d, env "mn" = mn at *
  obtain ⟨hq1, H2, H3⟩ := hOrder
  obtain rfl : mn = -n := by linear_combination hq1
  obtain ⟨H11, ⟨H12, H13⟩, H14⟩ := hF
  have he0 : e ≠ 0 := by
    intro h
    exact lc.ln_ne _ H14 (by simp [h])
  have hpn := L.shift (v := c + d * x) (e := n) (r := (P.pow (c + d * x) (-n))⁻¹) (-1) 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_zero, mul_one])
  simp only [hpn.2, inv_inv]
  have hp1 := L.shift (v := f + g * x) (e := m + 1) (r := P.pow (f + g * x) m * (f + g
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := m + 1 + -1) (r := P.pow (f + g * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x) (e := n + -1) (r := P.pow (a + b * x) n * (a + b
      * x)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := n) (r := (P.pow (c + d * x) (-n))⁻¹) (-1) 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + -1) (r := (P.pow (c + d * x) (-n))⁻¹ * (c + d
      * x)⁻¹) (-1) (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp5.2]
  have hn1 : m + 1 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : g * (m + 1) ≠ 0 := by
    rw [show g * (m + 1) = g * (m + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨hp1.1, mul_ne_zero ((L.pow.ne_zero _ _ H12)) ((L.pow.ne_zero _ _ H13))⟩, ⟨⟨⟨⟨hp1.1,
      ⟨H12, hp4.1, inv_ne_zero (right_ne_zero_of_mul (lc.ln_ne _ H14))⟩, H14⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H14 rfl⟩, ?_⟩
  have hx1 : P.pow (a + b * x) n ≠ 0 := (L.pow_ne H12)
  have hx2 : P.pow (c + d * x) (-n) ≠ 0 := (L.pow_ne H13)
  have hx3 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f + g * x) m = X1 at *
  generalize P.pow (a + b * x) n = X2 at *
  generalize P.pow (c + d * x) (-n) = X3 at *
  generalize I.ln (e * X2 * X3) = X4 at *
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders_holds_real : rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders.HoldsForAllExponents .real :=
  balanced_log_reduction_of_laws InterpretationLaws.real LogDerivativeLaws.real _ (by
    intro env hc
    simpa [rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc)

private theorem balanced_log_argument_derivative (K : PowerDerivativeLaws I P)
    {e a b c d n t : 𝕜}
    (hu : P.powDefined (a+b*t) n) (hv : P.powDefined (c+d*t) (-n)) :
    HasDerivAt (fun v => e * P.pow (a+b*v) n * P.pow (c+d*v) (-n))
      ((e * P.pow (a+b*t) n * P.pow (c+d*t) (-n)) * n * (b*c-a*d) *
        (a+b*t)⁻¹ * (c+d*t)⁻¹) t := by
  have h1 := K.hasDerivAt_comp_div (f := fun v => a+b*v) hu (show HasDerivAt (fun v => a + b*v) b t from by simpa using ((hasDerivAt_id' t).const_mul b).const_add a)
  have h2 := K.hasDerivAt_comp_div (f := fun v => c+d*v) hv (show HasDerivAt (fun v => c + d*v) d t from by simpa using ((hasDerivAt_id' t).const_mul d).const_add c)
  refine ((h1.const_mul e).mul h2).congr_deriv ?_
  have hA := K.ne_zero _ _ hu
  have hC := K.ne_zero _ _ hv
  generalize hX : a + b * t = X at hA ⊢
  generalize hY : c + d * t = Y at hC ⊢
  field_simp [hA, hC]
  subst X Y
  ring

theorem rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart_holds_complex : rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart.HoldsForAllExponentsWithHeads rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart.heads .complex :=
  .of_off_all_cuts (by decide) <|
    holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart.heads])
      (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => by
        obtain rfl := List.mem_singleton.1 he
        have K := PowerDerivativeLaws.complexWithHeads E
        simp [rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart,
          rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders,
          rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction, ConditionHoldsWithPowers,
          DefinedWithPowers, evalWithPowers] at hc hF ⊢
        obtain ⟨hs, _, _, hdet, hn⟩ := hc
        have hbal : env "mn" = -env "n" := by linear_combination hs
        rw [hbal] at hF ⊢
        refine ⟨hF.2.1, ⟨fun v =>
          (env "e" * (PowerExtension.complexWithHeads E).pow (env "a" + env "b" * v) (env "n") *
            (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * v) (-env "n")) * env "n" *
            (env "b" * env "c" - env "a" * env "d") * (env "a" + env "b" * v)⁻¹ * (env "c" + env "d" * v)⁻¹, ?_⟩⟩
        filter_upwards [hF.2.1.1.filter_mono nhdsWithin_le_nhds,
          hF.2.1.2.filter_mono nhdsWithin_le_nhds, hF.2.2.filter_mono nhdsWithin_le_nhds] with v hu hv hln
        refine ⟨balanced_log_argument_derivative K hu hv, ?_⟩
        have hu0 := K.ne_zero _ _ hu
        have hv0 := K.ne_zero _ _ hv
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hln hn) (sub_ne_zero.2 (by
          intro h; exact hdet (by linear_combination h)))) (inv_ne_zero hu0)) (inv_ne_zero hv0)) fun E _ =>
        balanced_log_reduction_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) _ (by
          intro env hc
          simp [rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] at hc
          exact ⟨hc.1, hc.2.1, hc.2.2.1⟩)

def rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnStationaryChart : CalculusRule :=
  { rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders with
    id := "integration.rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnStationaryChart"
    legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:14"
    conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0), .ne (.var "m") (.int (-1)),
      .ne (.var "g") (.int 0), .eq (.app2 .mul (.var "n") (.app2 .add
        (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)] }

private theorem stationary_balanced_log_reduction : rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnStationaryChart.HoldsOffAllCuts .complex := by
  let D := PowerDerivativeLaws.complex
  let L := InterpretationLaws.complex
  intro env hc t hF
  simp [rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnStationaryChart, rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders, rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "A" = A, env "B" = B, env "e" = e,
      env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "d" = d, env "mn" = mn at *
  obtain ⟨hs, hm, hg, hstat⟩ := hc
  have hstat' : n * (b*c-a*d) = 0 := by simpa [sub_eq_add_neg] using hstat
  obtain rfl : mn = -n := by linear_combination hs
  obtain ⟨hM, ⟨hU, hV⟩, hlog⟩ := hF
  have hp1 := L.shift (v := f + g * t) (e := m + 1) (r := PowerExtension.complex.pow (f + g * t) m * (f + g * t)) 1 1
      hM.self_of_nhds rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hg' : g * (m+1) ≠ 0 := mul_ne_zero hg (by intro h; apply hm; linear_combination h)
  have hden := hU.and hV |>.mono fun x ⟨hu, hv⟩ => And.intro (D.ne_zero _ _ hu) (D.ne_zero _ _ hv)
  refine ⟨⟨hM.mono (fun x h => D.defined_of_eq_add_int 1 h (by push_cast; ring)), hden.mono (fun _ h => Or.inl h)⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · have hshift := hV.mono fun x h => L.shift (v := c+d*x) (e := n)
        (r := (PowerExtension.complex.pow (c+d*x) (-n))⁻¹) (-1) 0 h rfl
        (by push_cast; ring) (by simp only [zpow_neg_one, zpow_zero, mul_one])
    refine ⟨⟨hM.mono (fun x h => D.defined_of_eq_add_int 1 h (by push_cast; ring)),
      ⟨hU, hshift.mono (fun _ h => h.1), hshift.mono (fun _ h => Or.inl (L.pow_ne h.1))⟩, ?_⟩,
      Or.inl ⟨hg, right_ne_zero_of_mul hg'⟩⟩
    filter_upwards [hshift, hlog] with v hshift hlog
    rw [show PowerExtension.complex.pow (PowerExtension.complex.pow (c + d*v) n) (-1) =
        PowerExtension.complex.pow (c + d*v) (-n) by
      simp only [PowerExtension.complex, Complex.cpow_neg_one] at hshift ⊢
      rw [hshift.2, inv_inv]]
    exact hlog
  · have harg : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => e * Complex.cpow (a + b*v) n * Complex.cpow (c + d*v) (-n)) 0 v := by
      filter_upwards [hU, hV] with v hU hV
      apply (balanced_log_argument_derivative D hU hV).congr_deriv
      rw [mul_assoc _ n, hstat', mul_zero, zero_mul, zero_mul]
    have hconst := eventually_const_of_hasDerivAt_zero harg
    have hw := D.hasDerivAt_comp_div (f := fun v => f+g*v) hp1.1
      (show HasDerivAt (fun v => f + g*v) g t from by simpa using ((hasDerivAt_id' t).const_mul g).const_add f)
    let C := A + B * Complex.log (e * (a+b*t)^n * (c+d*t)^(-n))
    have hz : B * n * (b*c + -(a*d)) = 0 := by simpa [sub_eq_add_neg, mul_assoc] using congrArg (B * ·) hstat'
    have hd := (hw.mul_const C).mul_const (g * (m+1))⁻¹
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
    · dsimp [C]
      rw [hp1.2]
      simp only [FieldInterpretation.complex, PowerExtension.complex]
      have ht := D.ne_zero _ _ hM.self_of_nhds
      field_simp [ht, hg, right_ne_zero_of_mul hg']
    · filter_upwards [hconst, hV] with v hc hv
      have hi := L.shift (v := c+d*v) (e := n)
        (r := (PowerExtension.complex.pow (c+d*v) (-n))⁻¹) (-1) 0 hv rfl
        (by push_cast; ring) (by simp only [zpow_neg_one, zpow_zero, mul_one])
      dsimp [C]
      rw [hz, zero_mul, zero_mul, neg_zero, add_zero]
      simp only [FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_neg_one] at hi ⊢
      rw [hi.2, inv_inv]
      exact congrArg (fun z => (f+g*v)^(m+1) * (A+B*Complex.log z) * (g*(m+1))⁻¹) hc

theorem rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnStationaryChart_holds_complex : rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnStationaryChart.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) stationary_balanced_log_reduction

/-- At x=1 the argument is x and the old order test forbids m=−2. -/
def balancedLogReductionSample {K : Type} [Field K] (s : String) : K :=
  if s = "m" then -2 else if s = "mn" then -1 else if s = "a" ∨ s = "d" then 0 else 1

theorem rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders_instance_real :
    (∀ c ∈ rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders.conditions, ConditionHoldsWithPowers .real .real balancedLogReductionSample c) ∧
    ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update balancedLogReductionSample "x" v) rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders, balancedLogReductionSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    have hY := add_pos zero_lt_one hv
    norm_num [rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders, rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction, balancedLogReductionSample,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_one, Real.one_rpow, hv, hY]

theorem rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart_instance_complex :
    (∀ c ∈ rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex balancedLogReductionSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart.varyingVariables (Function.update balancedLogReductionSample "x" v) (undefinedOnBranchCutsOf rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart.body rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart.offCutComplex) := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart, rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders, balancedLogReductionSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hY : ∀ᶠ v : ℂ in 𝓝 1, 1+v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1+v) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hX, hY] with v hv hY
    norm_num [rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnMovingChart, rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders, rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction, balancedLogReductionSample,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_one, Complex.one_cpow, Complex.slitPlane_ne_zero hv, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, undefinedOnBranchCutsOf, hv, hY]

/-- A stationary test point with logarithm argument −1, on the principal cut. -/
def stationaryBalancedLogReductionSample (s : String) : ℂ :=
  if s = "n" ∨ s = "mn" then 0 else if s = "e" then -1 else balancedLogReductionSample s

theorem rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnStationaryChart_instance_complex :
    (∀ c ∈ rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnStationaryChart.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex stationaryBalancedLogReductionSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnStationaryChart.varyingVariables (Function.update stationaryBalancedLogReductionSample "x" v) (undefinedOnBranchCutsOf rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnStationaryChart.body rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnStationaryChart.offCutComplex) := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnStationaryChart, rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders, stationaryBalancedLogReductionSample, balancedLogReductionSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hY : ∀ᶠ v : ℂ in 𝓝 1, 1+v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1+v) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hX, hY] with v hv hY
    norm_num [rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrdersOnStationaryChart, rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReductionWithBalancedOrders, rubi03_02_01Rule015LinearPowerTimesLinearInLogOfTwoLinearPowersReduction, stationaryBalancedLogReductionSample, balancedLogReductionSample,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_zero, Complex.one_cpow, Complex.slitPlane_ne_zero hv, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, undefinedOnBranchCutsOf, hv, hY]

end OSR.Rubi
