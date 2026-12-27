module

public import OSR.Rubi.Chapter03.Section03_04.ProofsRules002To003ByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes

@[expose] public section
noncomputable section

/-! # Lowering arbitrary orders over a logarithm of an inverse binomial -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisor : CalculusRule :=
  { rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate with
    id := "integration.rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisor"
    legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:2"
    conditions := [.ne (.var "d") (.int 0)] }

def rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnMovingChartAtAnyOrder : CalculusRule :=
  { rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate with
    id := "integration.rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnMovingChartAtAnyOrder"
    legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:2"
    offCutComplex := [(.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1))))) (.var "p")))]
    conditions := [.ne (.var "d") (.int 0), .ne (.app2 .mul (.var "e") (.var "p")) (.int 0)] }

def rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnStationaryChartAtAnyOrder : CalculusRule :=
  { rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate with
    id := "integration.rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnStationaryChartAtAnyOrder"
    legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:2"
    conditions := [.ne (.var "d") (.int 0), .eq (.app2 .mul (.var "e") (.var "p")) (.int 0)] }

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

private abbrev InverseBinomialLogDerivative (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (c d e p t : 𝕜) :=
  t ≠ 0 → P.powDefined (d + e * t⁻¹) p → I.lnDefined (c * P.pow (d + e*t⁻¹) p) →
  HasDerivAt (fun v => I.ln (c * P.pow (d + e*v⁻¹) p))
    (e * (-(t ^ 2)⁻¹) * (p / (d + e*t⁻¹))) t

omit [CharZero 𝕜] in
private theorem inverse_binomial_log_derivative {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (K : PowerDerivativeLaws I P) (lc : LogDerivativeLaws I) (c d e p t : 𝕜) :
    InverseBinomialLogDerivative I P c d e p t := by
  intro hx hd hlog
  have h := (hasDerivAt_inv hx).const_mul e |>.const_add d
  have hP := (K.hasDerivAt_comp_div (f := fun v => d + e*v⁻¹) hd h).const_mul c
  have hv := lc.ln_ne _ hlog
  convert (hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e*v⁻¹) p) (lc.ln _ hlog) hP) using 1
  have hu := K.ne_zero _ _ hd
  generalize P.pow (d + e * t⁻¹) p = W at hv ⊢
  generalize d + e * t⁻¹ = u at hu ⊢
  field_simp [hu, left_ne_zero_of_mul hv, right_ne_zero_of_mul hv]

private theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cs : List Condition)
    (hd : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env "d" ≠ 0)
    (hl : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
      ∀ t, InverseBinomialLogDerivative I P (env "c") (env "d") (env "e") (env "p") t) :
    ReductionHoldsForAllExponents I P "x" cs
      rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.body rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.result
      rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  have hn1 := hd env hcs
  have hL := hl env hcs t
  clear hd hl hcs
  simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  have hba0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x⁻¹) p)) (q + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow (d + e * v⁻¹) p)) hbd.self_of_nhds
    (((hL hba0 hbb.self_of_nhds hbc.self_of_nhds).const_mul _).const_add _))).mul_const _).fun_add
      (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) (q + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) q / (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) q = W2 at *
  generalize I.ln (c * P.pow (d + e * t⁻¹) p) = ln1 at *
  generalize hz2 : d + e * t⁻¹ = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp
  subst hz2 hz4
  grind

end

theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisor_holds_real : rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisor.HoldsForAllExponents .real :=
  rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisor_holds_of_laws _ _ PowerDerivativeLaws.real _
    (by intro env hc; simpa [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisor, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc)
    (fun _ _ _ => inverse_binomial_log_derivative PowerDerivativeLaws.real LogDerivativeLaws.real _ _ _ _ _)

def rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnMovingChartAtAnyOrder.heads : List HeadSemantics := []

theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnMovingChartAtAnyOrder_holds_complex : rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnMovingChartAtAnyOrder.HoldsForAllExponentsWithHeads rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnMovingChartAtAnyOrder.heads .complex :=
  .of_off_all_cuts (by decide) <|
    holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnMovingChartAtAnyOrder.heads])
      (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E _ =>
        rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisor_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow _
          (by intro env hc; simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc _ (List.mem_cons_self ..))
          (fun _ _ _ => inverse_binomial_log_derivative (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) _ _ _ _ _)

theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnStationaryChartAtAnyOrder_holds_complex : rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnStationaryChartAtAnyOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisor_holds_of_laws _ _ PowerDerivativeLaws.complex _
      (by intro env hc; simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc _ (List.mem_cons_self ..))
      (by
        intro env hc t _ _ _
        have hz : env "e" * env "p" = 0 := by
          simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rcases mul_eq_zero.mp hz with he | hp
        · simpa [he] using hasDerivAt_const t (FieldInterpretation.complex.ln (env "c" * PowerExtension.complex.pow (env "d") (env "p")))
        · simpa [hp, PowerExtension.complex, Complex.cpow_zero] using hasDerivAt_const t (FieldInterpretation.complex.ln (env "c")))

/-- The outer log order is `−1/2`, including at the stationary negative log argument. -/
def inverseBinomialSample {K : Type} [Field K] (e c : K) (s : String) : K :=
  if s = "e" then e else if s = "c" then c else if s = "q" then -(1/2) else if s = "b" then 0 else 1

theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisor_instance_real :
    (∀ c ∈ rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisor.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real (inverseBinomialSample 0 1) c) ∧
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update (inverseBinomialSample 0 1) "x" x) rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisor.body := by
  have hX : ∀ᶠ x : ℝ in 𝓝 1, x ≠ 0 := continuousAt_id.eventually_ne one_ne_zero
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisor, inverseBinomialSample, ConditionHoldsWithPowers, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.real]
  · filter_upwards [hX] with x hx
    norm_num [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionWithWrittenDivisor, rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, inverseBinomialSample, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.real, PowerExtension.real, hx, Real.one_rpow, Real.rpow_neg_one]

theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnMovingChartAtAnyOrder_instance_complex :
    (∀ c ∈ rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnMovingChartAtAnyOrder.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex (inverseBinomialSample 1 1) c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnMovingChartAtAnyOrder.varyingVariables
      (Function.update (inverseBinomialSample 1 1) "x" x) (undefinedOnBranchCutsOf rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnMovingChartAtAnyOrder.body rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnMovingChartAtAnyOrder.offCutComplex) := by
  have hX : ∀ᶠ x : ℂ in 𝓝 1, x ≠ 0 := continuousAt_id.eventually_ne one_ne_zero
  have hV : ∀ᶠ x : ℂ in 𝓝 1, (1+x⁻¹) ∈ Complex.slitPlane := by
    apply (continuousAt_const.add (continuousAt_inv₀ (one_ne_zero : (1 : ℂ) ≠ 0))).eventually_mem
    apply Complex.isOpen_slitPlane.mem_nhds
    norm_num [Complex.mem_slitPlane_iff]
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnMovingChartAtAnyOrder, inverseBinomialSample, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.complex]
  · filter_upwards [hX, hV] with x hx hv
    norm_num [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnMovingChartAtAnyOrder, rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, inverseBinomialSample, DefinedWithPowers, HasValueOffCuts, undefinedOnBranchCutsOf,
      evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, hx, Complex.one_cpow, Complex.cpow_one, Complex.cpow_neg_one, Complex.slitPlane_ne_zero (by simp : (1 : ℂ) ∈ Complex.slitPlane), PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, hv, Complex.slitPlane_ne_zero hv]

theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnStationaryChartAtAnyOrder_instance_complex :
    (∀ c ∈ rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnStationaryChartAtAnyOrder.conditions, ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex (inverseBinomialSample 0 (-1)) c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnStationaryChartAtAnyOrder.varyingVariables
      (Function.update (inverseBinomialSample 0 (-1)) "x" x) rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnStationaryChartAtAnyOrder.body := by
  have hX : ∀ᶠ x : ℂ in 𝓝 1, x ≠ 0 := continuousAt_id.eventually_ne one_ne_zero
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnStationaryChartAtAnyOrder, inverseBinomialSample, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.complex]
  · filter_upwards [hX] with x hx
    norm_num [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionOnStationaryChartAtAnyOrder, rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, inverseBinomialSample, DefinedWithPowers, HasValueOffCuts,
      evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, hx, Complex.one_cpow, Complex.cpow_one, Complex.cpow_neg_one, Complex.slitPlane_ne_zero (by simp : (1 : ℂ) ∈ Complex.slitPlane), PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed]

end OSR.Rubi
