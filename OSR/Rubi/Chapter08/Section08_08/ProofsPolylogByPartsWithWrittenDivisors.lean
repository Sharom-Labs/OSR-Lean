module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_08.StatedRules002To026
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutPoints
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Polylogarithm integration by parts with the written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- The only remaining tests ensure that the written reciprocals have a value. -/
def rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors : CalculusRule := { rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction with
  id := "integration.rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors"
  legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:18"
  conditions := [.or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0)), .ne (.var "m") (.int (-1))]
  offCutComplex := [] }

noncomputable def rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors.heads : List HeadSemantics := [Heads.polyLog]

private theorem log_affine_power_derivative (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I)
    {d e f n t : 𝕜} (hp : P.powDefined (d + e * t) n)
    (hl : I.lnDefined (f * P.pow (d + e * t) n)) :
    HasDerivAt (fun x => I.ln (f * P.pow (d + e * x) n)) (n * e * (d + e * t)⁻¹) t := by
  have h := L.ln_ne _ hl
  have hf := left_ne_zero_of_mul h
  have hw := right_ne_zero_of_mul h
  refine ((L.ln _ hl).comp t ((K.hasDerivAt_affine_pow_div hp).const_mul f)).congr_deriv ?_
  field_simp

private theorem rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis
    DLis) (hone : ∀ z ∈ DLis, I.lnDefined (1 - z)) (extra : List Condition)
    (hlog : ∀ (env : String → 𝕜) (t : 𝕜), (∀ c ∈ extra, ConditionHoldsWithPowers I P env c) →
      P.powDefined (env "d" + env "e" * t) (env "n") →
      I.lnDefined (env "f" * P.pow (env "d" + env "e" * t) (env "n")) →
      HasDerivAt (fun x => env "g" + env "h" * I.ln (env "f" * P.pow (env "d" + env "e" * x) (env "n")))
        (env "h" * (env "n" * env "e" * (env "d" + env "e" * t)⁻¹)) t) :
    ({ rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors with conditions := extra ++ rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors.conditions } : CalculusRule).HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have h := hc _ (List.mem_append_right _ (show _ ∈ rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors.conditions from List.mem_cons_self))
    have hab : env "a" ≠ 0 ∨ env "b" ≠ 0 := by
      simpa [rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h
    by_cases hb : env "b" = 0
    · simpa [rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors, rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction, DefinedWithPowers, evalWithPowers, Function.update_of_ne, hb] using hab.resolve_right (fun h => h hb)
    · simpa [rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors, rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "a") hb t
  refine reductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  have Hlog := hlog env t (fun c hc => hcs c (List.mem_append_left _ hc))
  have hcs := hcs _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp [ExcludedExpressionsNonzeroNear, rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors, rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head,
    pl.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "g" = g, env "h" = h, env "f" = f, env "d" = d, env "e" = e, env "n" =
      n, env "c" = c, env "a" = a, env "b" = b at *
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, c * (a + b * x) ∈ DLis := ‹_›
  have hz : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 := ‹_›
  have e1 : ∀ x, 1 + -(a * c) + -(b * c * x) = 1 - c * (a + b * x) := fun x => by ring
  have h1 : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -(a * c) + -(b * c * x)) :=
    hD.mono fun x h => e1 x ▸ (hone _ h)
  have h2 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := hz.mono fun _ => .inl
  have hz0 := hz.self_of_nhds
  have H := pl.hasDerivAt_const_mul_comp (s := 1) (g := fun v => a + b * v) hD.self_of_nhds hz0
    (hasDerivAt_const_add_const_mul (a := a) (b := b) (t := t))
  rw [one_add_one_eq_two, pl.one _ hD.self_of_nhds, ← e1] at H
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (f * P.pow (d + e * x) n) := ‹_›
  have h3 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) :=
    hn.mono fun x h => .inl (K.ne_zero _ _ h)
  have hu0 := K.ne_zero _ _ hn.self_of_nhds
  have H2 := Hlog hn.self_of_nhds hl.self_of_nhds
  have hm : m + 1 ≠ 0 := fun h => ‹m ≠ -1› (eq_neg_of_add_eq_zero_left h)
  have hx : ∀ᶠ x in 𝓝 t, P.powDefined x m := ‹_›
  have h4 := hx.mono fun _ hv => K.defined_add_one hv
  refine ⟨by from_hyps, fun Φ H3 H4 => ⟨by from_hyps, ?_⟩⟩
  have hx0 := K.ne_zero _ _ hx.self_of_nhds
  have hq1 : P.pow t (m + 1) = P.pow t m * t := by
    simpa using K.pow_add_int t m 1 hx0
  refine ((((((K.hasDerivAt_pow_div h4.self_of_nhds).fun_mul H2).fun_mul H).mul_const
    (m + 1)⁻¹).fun_add (H3.const_mul (b * (m + 1)⁻¹))).fun_add
      ((H4.const_mul (e * h * n * (m + 1)⁻¹)).fun_neg)).congr_deriv ?_
  simp only [Function.comp, hq1, div_eq_mul_inv]
  generalize I.ln (f * _) = v1
  generalize I.ln (1 + _ + _) = v2
  generalize Lis 2 _ = v3
  field_simp
  ring

theorem rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors.heads rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors.heads, Heads.polyLog],
    fun E hE => rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors.heads])))
      (fun z hz => show 0 < 1 - z from by linarith [show z < 1 from hz]) []
      (fun _ _ _ hp hl => ((log_affine_power_derivative (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) hp hl).const_mul _).const_add _)⟩

/-- The only remaining tests ensure that the written reciprocals have a value. -/
def rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors : CalculusRule := { rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts with
  id := "integration.rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors"
  legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:24"
  conditions := [.or (.ne (.var "a") (.int 0)) (.ne (.var "b") (.int 0))]
  offCutComplex := [] }

noncomputable def rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors.heads : List HeadSemantics := [Heads.polyLog]

private theorem rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis)
    (hone : ∀ z ∈ DLis, I.lnDefined (1 - z)) (extra : List Condition)
    (hlog : ∀ (env : String → 𝕜) (t : 𝕜), (∀ c ∈ extra, ConditionHoldsWithPowers I P env c) →
      P.powDefined (env "d" + env "e" * t) (env "n") →
      I.lnDefined (env "f" * P.pow (env "d" + env "e" * t) (env "n")) →
      HasDerivAt (fun x => env "g" + env "h" * I.ln (env "f" * P.pow (env "d" + env "e" * x) (env "n")))
        (env "h" * (env "n" * env "e" * (env "d" + env "e" * t)⁻¹)) t) :
    ({ rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors with conditions := extra ++ rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors.conditions } : CalculusRule).HoldsAwayFromExcludedPointsWithPowers I P := by
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    have h := hc _ (List.mem_append_right _ (show _ ∈ rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors.conditions from List.mem_cons_self))
    have hab : env "a" ≠ 0 ∨ env "b" ≠ 0 := by
      simpa [rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h
    by_cases hb : env "b" = 0
    · simpa [rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors, rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts, DefinedWithPowers, evalWithPowers, Function.update_of_ne, hb] using hab.resolve_right (fun h => h hb)
    · simpa [rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors, rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts, DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear (env "a") hb t
  refine sharedIntegralReductionHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF Φ hΦ => ?_
  have Hlog := hlog env t (fun c hc => hcs c (List.mem_append_left _ hc))
  simp [ExcludedExpressionsNonzeroNear, rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors, rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByParts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head,
    pl.dom, K.pow_neg_one, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
    I.toInt?_eq] at hF hΦ ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h, env "n" = n, env "m" = m at *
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
  have H4 := pl.hasDerivAt_const_mul_comp (s := 1) (g := fun v => a + b * v) hD.self_of_nhds hz0
    (hasDerivAt_const_add_const_mul_id a b t)
  rw [one_add_one_eq_two, pl.one _ hD.self_of_nhds, ← e1, div_eq_mul_inv] at H4
  have H5 := Hlog hu.self_of_nhds hl.self_of_nhds
  refine ((((H1.fun_mul H5).fun_mul H4).fun_add
    (H2.const_mul b)).fun_add (H3.const_mul (e * h * n)).fun_neg).congr_deriv ?_
  ring

theorem rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors.heads rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors.heads, Heads.polyLog],
    fun E hE => rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors.heads])))
      (fun z hz => show 0 < 1 - z from by linarith [show z < 1 from hz])
      [] (fun _ _ _ hp hl => ((log_affine_power_derivative (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) hp hl).const_mul _).const_add _)⟩

def polylogByPartsLogArgument : Expr :=
  .app2 .mul (.var "f") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))

def polylogByPartsVaryingLog : Condition := .ne (.app2 .mul (.var "e") (.var "n")) (.int 0)
def polylogByPartsConstantLogFactor : Condition :=
  .eq (.app2 .mul (.app2 .mul (.var "h") (.var "e")) (.var "n")) (.int 0)

private theorem branchCutsAreThin_polylogByPartsLogArgument (E : HeadInterpretation ℂ) {F : Expr} {cs : List Condition}
    (hln : containsSubterm (.app1 .ln polylogByPartsLogArgument) F = true)
    (harg : containsSubterm polylogByPartsLogArgument F = true)
    (hpow : containsSubterm (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")) F = true)
    (hvar : polylogByPartsVaryingLog ∈ cs) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs F [polylogByPartsLogArgument] :=
  branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (by simpa using harg) fun env hc t hF a ha => by
    obtain rfl := List.mem_singleton.1 ha
    have hvar' : env "e" * env "n" ≠ 0 := by
      simpa [polylogByPartsVaryingLog, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc _ hvar
    have h := (hF _ hln).self_of_nhds.2
    have hz : env "f" * (env "d" + env "e" * t) ^ env "n" ≠ 0 := by
      simpa [polylogByPartsLogArgument, evalWithPowers, PowerExtension.complexWithHeads, Function.update_of_ne,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using h
    have hp := pow_defined_of_definedWithPowers _ (by decide) (hF _ hpow)
    simp only [evalWithPowers, Function.update_self, Function.update_of_ne (show "d" ≠ "x" by decide),
      Function.update_of_ne (show "e" ≠ "x" by decide)] at hp
    refine ((((HasNonzeroDerivativeNear.var t).const_mul (left_ne_zero_of_mul hvar')).const_add (env "d")).pow
      (right_ne_zero_of_mul hvar') hp |>.const_mul (left_ne_zero_of_mul hz)).congr fun v => ?_
    simp [polylogByPartsLogArgument, evalWithPowers, PowerExtension.complexWithHeads, Function.update_of_ne]

private theorem derivative_of_constant_log_factor (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ)
    (hc : ∀ c ∈ [polylogByPartsConstantLogFactor], ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env c) :
    HasDerivAt (fun x => env "g" + env "h" * (FieldInterpretation.complex.withHeadInterpretation E).ln
      (env "f" * (PowerExtension.complexWithHeads E).pow (env "d" + env "e" * x) (env "n")))
      (env "h" * (env "n" * env "e" * (env "d" + env "e" * t)⁻¹)) t := by
  have hz : env "h" * env "e" * env "n" = 0 := by
    simpa [polylogByPartsConstantLogFactor, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc polylogByPartsConstantLogFactor (by simp)
  rcases mul_eq_zero.mp hz with hh | hn
  · rcases mul_eq_zero.mp hh with hh | he
    · simpa [hh] using hasDerivAt_const t (env "g")
    · simpa [he] using hasDerivAt_const t (env "g" + env "h" * Complex.log (env "f" * env "d" ^ env "n"))
  · simpa [hn, PowerExtension.complexWithHeads, Complex.cpow_zero, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex] using hasDerivAt_const t (env "g" + env "h" * Complex.log (env "f"))

/-- Where the logarithm varies, stay off its complex cut. -/
def rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithVaryingLogarithm : CalculusRule := { rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors with
  id := "integration.rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithVaryingLogarithm"
  offCutComplex := [polylogByPartsLogArgument]
  conditions := polylogByPartsVaryingLog :: rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors.conditions }

noncomputable def rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithVaryingLogarithm.heads : List HeadSemantics := [Heads.polyLog]

theorem rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithVaryingLogarithm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithVaryingLogarithm.heads rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithVaryingLogarithm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_excludedExpressionsNonzero (by decide)
    (by simp [AllHeadsHaveMeaning, rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithVaryingLogarithm.heads, Heads.polyLog])
    (fun E _ => branchCutsAreThin_polylogByPartsLogArgument E (by decide) (by decide) (by decide) (by simp [rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithVaryingLogarithm]))
    fun E hE => rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors_holds_of_laws
      (InterpretationLaws.complex_away_from_log_cut E).pow
      (PolyLogDerivativeLaws.complex_away_from_log_cut hE)
      (fun _ hz => one_sub_mem_slitPlane_of_mem_polyLogPlane hz) [polylogByPartsVaryingLog]
      (fun _ _ _ hp hl => ((log_affine_power_derivative (InterpretationLaws.complex_away_from_log_cut E).pow
        (LogDerivativeLaws.complex_away_from_log_cut E) hp hl).const_mul _).const_add _)

/-- When the logarithmic factor is constant, its argument may lie on the complex cut. -/
def rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithConstantLogarithmFactor : CalculusRule := { rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors with
  id := "integration.rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithConstantLogarithmFactor"
  conditions := polylogByPartsConstantLogFactor :: rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors.conditions }

noncomputable def rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithConstantLogarithmFactor.heads : List HeadSemantics := [Heads.polyLog]

theorem rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithConstantLogarithmFactor_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithConstantLogarithmFactor.heads rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithConstantLogarithmFactor .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithConstantLogarithmFactor.heads, Heads.polyLog], fun E hE => ?_⟩
  exact rubi08_08Rule020XPowerTimesLinearInLogOfLinearPowerTimesPolylogOfLinearReductionWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (PolyLogDerivativeLaws.complex hE) (fun _ hz => Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_polyLogPlane hz))
    [polylogByPartsConstantLogFactor] (fun env t hc _ _ => derivative_of_constant_log_factor E env t hc)

/-- Where the logarithm varies, stay off its complex cut. -/
def rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithVaryingLogarithm : CalculusRule := { rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors with
  id := "integration.rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithVaryingLogarithm"
  offCutComplex := [polylogByPartsLogArgument]
  conditions := polylogByPartsVaryingLog :: rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors.conditions }

noncomputable def rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithVaryingLogarithm.heads : List HeadSemantics := [Heads.polyLog]

theorem rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithVaryingLogarithm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithVaryingLogarithm.heads rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithVaryingLogarithm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_excludedExpressionsNonzero (by decide)
    (by simp [AllHeadsHaveMeaning, rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithVaryingLogarithm.heads, Heads.polyLog])
    (fun E _ => branchCutsAreThin_polylogByPartsLogArgument E (by decide) (by decide) (by decide) (by simp [rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithVaryingLogarithm]))
    fun E hE => rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors_holds_of_laws
      (InterpretationLaws.complex_away_from_log_cut E).pow
      (PolyLogDerivativeLaws.complex_away_from_log_cut hE)
      (fun _ hz => one_sub_mem_slitPlane_of_mem_polyLogPlane hz) [polylogByPartsVaryingLog]
      (fun _ _ _ hp hl => ((log_affine_power_derivative (InterpretationLaws.complex_away_from_log_cut E).pow
        (LogDerivativeLaws.complex_away_from_log_cut E) hp hl).const_mul _).const_add _)

/-- When the logarithmic factor is constant, its argument may lie on the complex cut. -/
def rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithConstantLogarithmFactor : CalculusRule := { rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors with
  id := "integration.rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithConstantLogarithmFactor"
  conditions := polylogByPartsConstantLogFactor :: rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors.conditions }

noncomputable def rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithConstantLogarithmFactor.heads : List HeadSemantics := [Heads.polyLog]

theorem rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithConstantLogarithmFactor_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithConstantLogarithmFactor.heads rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithConstantLogarithmFactor .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithConstantLogarithmFactor.heads, Heads.polyLog], fun E hE => ?_⟩
  exact rubi08_08Rule023XPowerTimesPolynomialTimesLinearInLogOfLinearPowerTimesPolylogOfLinearByPartsWithWrittenDivisors_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (PolyLogDerivativeLaws.complex hE) (fun _ hz => Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_polyLogPlane hz))
    [polylogByPartsConstantLogFactor] (fun env t hc _ _ => derivative_of_constant_log_factor E env t hc)

end OSR.Rubi
