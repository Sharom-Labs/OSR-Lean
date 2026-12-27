module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_08.StatedRules002To026
public import OSR.Toolkit.PolyLog
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutPoints
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.PolyLogArcs
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.8: proofs (core v2 layout, docs/core-v2.md)

By parts with a polynomial and a logarithm; the rules leave out the point where `a + b x = 0`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 8.8 #23, in any interpretation with these laws. -/
theorem rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis)
    (hone : ∀ z ∈ DLis, I.lnDefined (1 - z)) (hln : ∀ z, I.lnDefined z → HasDerivAt I.ln z⁻¹ z)
    (hne : ∀ z, I.lnDefined z → z ≠ 0) : rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "b") (.int 0)) (by simp [rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts])
    simpa [rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "a") hb t
  refine sharedIntegralReductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF Φ hΦ => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head,
    pl.dom, K.pow_neg_one, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
    I.toInt?_eq] at hcs hF hΦ ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h, env "n" = n at *
  obtain ⟨-, -, hf, -, -, hc, hb⟩ := hcs
  obtain ⟨⟨⟨hPx, hu, hl⟩, hD⟩, hz⟩ := hF
  obtain ⟨H1, H2, H3⟩ := hΦ
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ hone _ h
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have h3 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) :=
    hu.mono fun x h => .inl (K.ne_zero _ _ h)
  refine ⟨by from_hyps, by from_hyps, ?_⟩
  have hz0 : a + b * t ≠ 0 := hz.self_of_nhds
  have hu0 := K.ne_zero _ _ hu.self_of_nhds
  have hw := right_ne_zero_of_mul (hne _ hl.self_of_nhds)
  have H4 := pl.comp (s := 1) (w := fun x => c * (a + b * x)) (ρ := b * (a + b * t)⁻¹)
    hD.self_of_nhds (mul_ne_zero hc hz0)
    (((hasDerivAt_const_add_const_mul_id a b t).const_mul c).congr_deriv (by field_simp))
  rw [one_add_one_eq_two, pl.one _ hD.self_of_nhds, ← e1] at H4
  have H5 := (hln _ hl.self_of_nhds).comp t ((K.hasDerivAt_comp_div (f := fun x => d + e * x)
    hu.self_of_nhds (hasDerivAt_const_add_const_mul_id d e t)).const_mul f)
  have H5 : HasDerivAt (fun x => I.ln (f * P.pow (d + e * x) n)) (n * e * (d + e * t)⁻¹) t :=
    H5.congr_deriv (by field_simp)
  refine ((((H1.fun_mul ((H5.const_mul h).const_add g)).fun_mul H4).fun_add
    (H2.const_mul b)).fun_add (H3.const_mul (e * h * n)).fun_neg).congr_deriv ?_
  ring

/-- RUBI 8.8 #23, over ℝ. -/
theorem rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.heads rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.heads, Heads.polyLog, Heads.isPolynomial],
    fun E hE => rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.heads])))
      (fun z hz => show 0 < 1 - z from by linarith [show z < 1 from hz])
      (fun z hz => Real.hasDerivAt_log (show 0 < z from hz).ne')
      fun z hz => (show 0 < z from hz).ne'⟩

/-- RUBI 8.8 #23, over ℂ off the branch cut of `ln(f (d + e x)^n)`. -/
theorem rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.heads rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_excludedExpressionsNonzero (by decide) (by simp [AllHeadsHaveMeaning, rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.heads, Heads.polyLog, Heads.isPolynomial])
    (fun E _ => branchCutsAreThin_mul_linear_pow (by decide) (by decide) (by decide) (by decide)
      (by simp [rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts]) (by simp [rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts]) (by simp [rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts]) (by decide) (by decide))
    fun E hE => rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi08_08Rule021PolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.heads]))) (fun _ hz => one_sub_mem_slitPlane_of_mem_polyLogPlane hz)
      (LogDerivativeLaws.complex_away_from_log_cut E).ln fun _ hz => Complex.slitPlane_ne_zero hz

/-- RUBI 8.8 #19, in any interpretation with these laws. -/
theorem rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion.conditions rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion.body rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion.result rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion.integrals := by
  intro env hcs t hF
  simp [rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, assignmentWithIntegralValues, pl.head,
    pl.dom, K.pow_neg_one, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
    I.toInt?_eq] at hcs hF ⊢
  generalize env "c" = c, env "e" = e, env "g" = g, env "h" = h, env "m" = m at *
  obtain ⟨-, ⟨k, rfl⟩, -, -, ⟨⟨hP, hC⟩, -⟩, -, -, -⟩ := hcs
  obtain ⟨⟨⟨hm, hPx⟩, hl⟩, hD⟩ := hF
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hm.mono fun x h => K.ne_zero _ _ h
  have h1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ P.powDefined x (-1) := hx.mono fun _ => .inl
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined x (-(k : 𝕜) + -1) := hx.mono fun x h => by
    simpa using K.int_defined x (-k + -1) h
  refine ⟨by from_hyps, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.const_mul _).fun_add H2).congr_deriv ?_
  have ht := hx.self_of_nhds
  have e1 : P.pow t (k : 𝕜) * P.pow t (-(k : 𝕜) + -1) = t⁻¹ := by
    rw [show (-(k : 𝕜) + -1) = ((-k + -1 : ℤ) : 𝕜) by push_cast; ring, K.pow_int, K.pow_int,
      ← zpow_add₀ ht, show k + (-k + -1) = -1 by ring, zpow_neg_one]
  linear_combination -(I.ext.bind ⟨"rubi1", "Coeff"⟩ [fun v => I.ext.fn "Px" [v]] [-(k : 𝕜) + -1] *
    (g + h * I.ln (1 + e * t)) * Lis 2 (c * t)) * e1

/-- RUBI 8.8 #19, over ℝ. -/
theorem rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion.heads rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion.heads, Heads.polyLog, Heads.isPolynomial, Heads.polynomialCoefficient],
    fun E hE => rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion.heads])))⟩

/-- RUBI 8.8 #19, over ℂ. -/
theorem rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion.heads rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion.heads, Heads.polyLog, Heads.isPolynomial, Heads.polynomialCoefficient],
    fun E hE => rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion.heads])))⟩

/-- RUBI 8.8 #24, in any interpretation with these laws. -/
theorem rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis)
    (hone : ∀ z ∈ DLis, I.lnDefined (1 - z)) (hln : ∀ z, I.lnDefined z → HasDerivAt I.ln z⁻¹ z)
    (hne : ∀ z, I.lnDefined z → z ≠ 0) : rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc (.ne (.var "b") (.int 0)) (by simp [rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts])
    simpa [rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "a") hb t
  refine sharedIntegralReductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF Φ hΦ => ?_
  simp [ExcludedExpressionsNonzeroNear, rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head,
    pl.dom, K.pow_neg_one, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
    I.toInt?_eq] at hcs hF hΦ ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h, env "n" = n, env "m" = m at *
  obtain ⟨-, -, -, -, hf, -, -, hc, hb⟩ := hcs
  obtain ⟨⟨⟨⟨hm, hPx⟩, hu, hl⟩, hD⟩, hz⟩ := hF
  obtain ⟨H1, H2, H3⟩ := hΦ
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ hone _ h
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have h3 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) :=
    hu.mono fun x h => .inl (K.ne_zero _ _ h)
  refine ⟨by from_hyps, by from_hyps, ?_⟩
  have hz0 : a + b * t ≠ 0 := hz.self_of_nhds
  have hu0 := K.ne_zero _ _ hu.self_of_nhds
  have hw := right_ne_zero_of_mul (hne _ hl.self_of_nhds)
  have H4 := pl.comp (s := 1) (w := fun x => c * (a + b * x)) (ρ := b * (a + b * t)⁻¹)
    hD.self_of_nhds (mul_ne_zero hc hz0)
    (((hasDerivAt_const_add_const_mul_id a b t).const_mul c).congr_deriv (by field_simp))
  rw [one_add_one_eq_two, pl.one _ hD.self_of_nhds, ← e1] at H4
  have H5 := (hln _ hl.self_of_nhds).comp t ((K.hasDerivAt_comp_div (f := fun x => d + e * x)
    hu.self_of_nhds (hasDerivAt_const_add_const_mul_id d e t)).const_mul f)
  have H5 : HasDerivAt (fun x => I.ln (f * P.pow (d + e * x) n)) (n * e * (d + e * t)⁻¹) t :=
    H5.congr_deriv (by field_simp)
  refine ((((H1.fun_mul ((H5.const_mul h).const_add g)).fun_mul H4).fun_add
    (H2.const_mul b)).fun_add (H3.const_mul (e * h * n)).fun_neg).congr_deriv ?_
  ring

/-- RUBI 8.8 #24, over ℝ. -/
theorem rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.heads rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.heads, Heads.polyLog, Heads.isPolynomial],
    fun E hE => rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.heads])))
      (fun z hz => show 0 < 1 - z from by linarith [show z < 1 from hz])
      (fun z hz => Real.hasDerivAt_log (show 0 < z from hz).ne')
      fun z hz => (show 0 < z from hz).ne'⟩

/-- RUBI 8.8 #24, over ℂ off the branch cut of `ln(f (d + e x)^n)`. -/
theorem rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.heads rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_excludedExpressionsNonzero (by decide) (by simp [AllHeadsHaveMeaning, rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.heads, Heads.polyLog, Heads.isPolynomial])
    (fun E _ => branchCutsAreThin_mul_linear_pow (by decide) (by decide) (by decide) (by decide)
      (by simp [rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts]) (by simp [rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts]) (by simp [rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts]) (by decide) (by decide))
    fun E hE => rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts.heads]))) (fun _ hz => one_sub_mem_slitPlane_of_mem_polyLogPlane hz)
      (LogDerivativeLaws.complex_away_from_log_cut E).ln fun _ hz => Complex.slitPlane_ne_zero hz

end

end OSR.Rubi
