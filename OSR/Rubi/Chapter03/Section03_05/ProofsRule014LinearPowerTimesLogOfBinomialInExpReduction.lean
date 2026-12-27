module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRule014
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.PolyLog
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs (core v2 layout, docs/core-v2.md)

By parts, with `Li₂(-e (F^(c (a + b x)))^n)`, over ℝ. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

private theorem exp_log_parts_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (B : ExponentialBaseLaws I P) (pl :
    PolyLogDerivativeLaws I Lis DLis) (hlD : ∀ z, I.lnDefined z → 1 - z ∈ DLis)
    (cs : List Condition) (hc : .ne (.var "c") (.int 0) ∈ cs) (hb : .ne (.var "b") (.int 0) ∈ cs)
    (hn : .ne (.var "n") (.int 0) ∈ cs) (hF₁ : .ne (.var "F") (.int 1) ∈ cs) :
    ReductionHoldsForAllExponents I P "x" cs rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.body rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.result rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.integrals := by
  intro env hcs t hF
  have hguard : env "c" ≠ 0 ∧ env "b" ≠ 0 ∧ env "n" ≠ 0 ∧ env "F" ≠ 1 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
      And.intro (hcs _ hc) (And.intro (hcs _ hb) (And.intro (hcs _ hn) (hcs _ hF₁)))
  clear hcs hc hb hn hF₁
  simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    I.toInt?_eq, K.pow_neg_one] at hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "e" = e, env "F" = F, env "c" = c, env "a" =
      a, env "b" = b, env "n" = n at *
  casesm* _ ∧ _
  have hb : b ≠ 0 := ‹_›
  have hc : c ≠ 0 := ‹_›
  have hn : n ≠ 0 := ‹_›
  have hm : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) m := ‹_›
  have hm' : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (m + -1) :=
    eventually_pow_defined_of_int_shift K (-1) hm (by push_cast; rfl)
  have hF1 : ∀ᶠ x in 𝓝 t, P.powDefined F (c * (a + b * x)) := ‹_›
  have hF2 : ∀ᶠ x in 𝓝 t, P.powDefined (P.pow F (c * (a + b * x))) n := ‹_›
  obtain ⟨hl, -⟩ := B.lnDefined_of_exponent_deriv_ne_zero ((hasDerivAt_const_add_const_mul_id a b t).const_mul c) (mul_ne_zero hc hb) hF1
  have hL := B.ln_ne _ hl ‹_›
  have hD : ∀ᶠ x in 𝓝 t, -(e * P.pow (P.pow F (c * (a + b * x))) n) ∈ DLis :=
    ‹∀ᶠ x in 𝓝 t, I.lnDefined (1 + e * P.pow (P.pow F (c * (a + b * x))) n)›.mono fun x h => by
      simpa using hlD _ h
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have hP := pl.hasDerivAt_exp_pow (d := -e) (s := 1) K A hl hF2.self_of_nhds
    (by simpa using hD.self_of_nhds)
  simp only [neg_mul] at hP
  rw [one_add_one_eq_two, pl.one _ hD.self_of_nhds, sub_neg_eq_add] at hP
  obtain ⟨-, H2⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt K hm.self_of_nhds
  refine ((((H2.fun_mul hP).mul_const ((I.ln F)⁻¹ * (n⁻¹ * (c⁻¹ * b⁻¹)))).fun_neg).fun_add
    (H1.const_mul (g * m * ((I.ln F)⁻¹ * (n⁻¹ * (c⁻¹ * b⁻¹)))))).congr_deriv ?_
  field_simp
  ring

/-- RUBI 3.5 #7, in any interpretation with these laws. -/
theorem rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (B : ExponentialBaseLaws I P) (pl :
    PolyLogDerivativeLaws I Lis DLis) (hlD : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.conditions rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.body rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.result rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.integrals := exp_log_parts_of_laws K A B pl hlD _
      (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction]) (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction]) (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction]) (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction])

/-- RUBI 3.5 #7, over ℝ. -/
theorem rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.heads rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.heads, Heads.polyLog],
    fun E hE => rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (ExponentialBaseLaws.real E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.heads])))
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction` over ℂ, off the branch cuts. -/
theorem rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.heads rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.heads, Heads.polyLog])
    (fun E _ => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have he' := ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction])
      have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction])
      have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction])
      have hn := ne_zero_of_conditionHoldsWithPowers hcs "n" (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction])
      have hF1 : env "F" ≠ 1 := by
        have := hcs (.ne (.var "F") (.int 1)) (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction])
        simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using this
      have h1 : ∀ᶠ v in 𝓝 t, env "F" ∈ Complex.slitPlane ∨
          (env "F" ≠ 0 ∧ ∃ k : ℤ, env "c" * (env "a" + env "b" * v) = k) :=
        (hF (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (by decide)).mono fun v hv => by
          simpa [evalWithPowers, PowerExtension.complexWithHeads] using hv.2.2.resolve_left (by simp [Expr.closed])
      have h2 := (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add (env "a")).const_mul hc
      exact ((((h2.const_pow hF1 h1).pow hn (by
        simpa [evalWithPowers, PowerExtension.complexWithHeads] using (pow_defined_of_definedWithPowers (n := "n") (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (by decide) (hF _ (by decide))))).const_mul he').const_add
          1).congr fun v => by simp [evalWithPowers, PowerExtension.complexWithHeads])
    fun E hE => rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (ExponentialBaseLaws.complex_away_from_log_cut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.heads]))) one_sub_mem_polyLogPlane

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Integration by parts only divides by `b c n log(F)`. -/
def rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors : CalculusRule :=
  { rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction with
    id := "integration.rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors"
    legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:7"
    description := "Reduce the exponential logarithm with only the written divisors"
    conditions := [.ne (.var "c") (.int 0), .ne (.var "b") (.int 0), .ne (.var "n") (.int 0), .ne (.var "F") (.int 1)] }

noncomputable def rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors.heads : List HeadSemantics := rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.heads

theorem rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors_holds_real :
    rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors.HoldsForAllExponentsWithHeads rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors.heads .real :=
  ⟨rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction_holds_real.1, fun E hE =>
    exp_log_parts_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (ExponentialBaseLaws.real E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors.heads, rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.heads])))
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz]) _  (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors]) (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors]) (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors]) (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors])⟩

theorem rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors.heads rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors.heads, rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.heads, Heads.polyLog])
    (fun E _ env hcs t hF => by
      by_cases he0 : env "e" = 0
      · refine (hF.mono fun z hz => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2
          ⟨hz, fun arg harg => ?_⟩).eventually_nhds.frequently
        obtain rfl := List.mem_singleton.1 harg
        refine ⟨hz.2.1, ?_⟩
        simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors, rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction, evalWithPowers, Function.update, he0]
      · have hthin : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
            (PowerExtension.complexWithHeads E) "x"
            (.ne (.var "e") (.int 0) :: rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors.conditions) rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors.body rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors.offCutComplex :=
        branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hcs t hF e he => by
          obtain rfl := List.mem_singleton.1 he
          have he' := ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors])
          have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors])
          have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors])
          have hn := ne_zero_of_conditionHoldsWithPowers hcs "n" (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors])
          have hF1 : env "F" ≠ 1 := by
            have := hcs (.ne (.var "F") (.int 1)) (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors])
            simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using this
          have h1 : ∀ᶠ v in 𝓝 t, env "F" ∈ Complex.slitPlane ∨
              (env "F" ≠ 0 ∧ ∃ k : ℤ, env "c" * (env "a" + env "b" * v) = k) :=
            (hF (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (by decide)).mono fun v hv => by
              simpa [evalWithPowers, PowerExtension.complexWithHeads] using hv.2.2.resolve_left (by simp [Expr.closed])
          have h2 := (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add (env "a")).const_mul hc
          exact ((((h2.const_pow hF1 h1).pow hn (by
            simpa [evalWithPowers, PowerExtension.complexWithHeads] using (pow_defined_of_definedWithPowers (n := "n") (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (by decide) (hF _ (by decide))))).const_mul he').const_add
              1).congr fun v => by simp [evalWithPowers, PowerExtension.complexWithHeads]
        exact hthin env (fun cond hm => (List.mem_cons.1 hm).elim
          (fun h => by subst cond; simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using he0) (hcs cond)) t hF)

    fun E hE => exp_log_parts_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (ExponentialBaseLaws.complex_away_from_log_cut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors.heads, rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction.heads]))) one_sub_mem_polyLogPlane _  (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors]) (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors]) (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors]) (by simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors])

/-- The constant-log case: the listed logarithm argument is identically `1`. -/
def exponentialLogPartsSample (s : String) : ℂ :=
  if s = "F" then 2 else if s = "a" ∨ s = "e" ∨ s = "g" ∨ s = "m" then 0 else 1

/-- The chart admits the zero logarithmic weight and a constant affine factor. -/
theorem rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors_instance :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors.heads ∧
      (∀ c ∈ rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors.conditions, ConditionHoldsWithPrincipalValues
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex exponentialLogPartsSample c) ∧
      ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors.varyingVariables (Function.update exponentialLogPartsSample "x" x) rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors_holds_complex.1
  refine ⟨E, hE, ?_, ?_⟩
  · intro c hc
    simp [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, exponentialLogPartsSample]
  · have hcont : ContinuousAt (fun x : ℂ => (2 : ℂ) ^ x) 0 := by
      simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
      fun_prop
    have hnear : ∀ᶠ x : ℂ in 𝓝 0, (2 : ℂ) ^ x ∈ Complex.slitPlane :=
      hcont (Complex.isOpen_slitPlane.mem_nhds (by simp))
    filter_upwards [hnear] with x hx
    norm_num [rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReductionWithWrittenDivisors, rubi03_05Rule014LinearPowerTimesLogOfBinomialInExpReduction, exponentialLogPartsSample, HasValueOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
      Expr.closed, evalWithPowers, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PrincipalDomain.complex, hx]

end

end OSR.Rubi
