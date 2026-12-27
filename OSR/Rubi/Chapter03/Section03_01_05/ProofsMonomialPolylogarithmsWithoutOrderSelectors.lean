module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules046To058
public import OSR.Toolkit.PolyLog
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.ExcludedArguments
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Monomial polylogarithm reductions without order selectors -/
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- Over the reals, only the algebraic requirements remain. -/
def rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors : CalculusRule :=
  { rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction with
    id := "integration.rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:32"
    offCutComplex := []
    conditions := [.eq (.app2 .mul (.var "d") (.var "e")) (.int 1), .ne (.var "m") (.int 0)] }
noncomputable def rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors.heads : List HeadSemantics := rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.heads

def rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors : CalculusRule :=
  { rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction with
    id := "integration.rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:32"
    conditions := [.eq (.app2 .mul (.var "d") (.var "e")) (.int 1), .ne (.var "m") (.int 0), .ne (.var "n") (.int 0)] }
noncomputable def rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors.heads : List HeadSemantics := rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.heads

theorem rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (L : LogDerivativeLaws I) (pl :
    PolyLogDerivativeLaws I Lis DLis) (hlD : ∀ z, I.lnDefined z → 1 - z ∈ DLis) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors.conditions rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors.body rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors.result rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors, rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" =
      c, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have hm : m ≠ 0 := ‹_›
  have hx : ∀ᶠ x in 𝓝 t, P.powDefined x m := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, -(d * f * P.pow x m) ∈ DLis :=
    ‹∀ᶠ x in 𝓝 t, I.lnDefined (d * (e + f * P.pow x m))›.mono fun x h => by
      have := hlD _ h
      rwa [show 1 - d * (e + f * P.pow x m) = -(d * f * P.pow x m) by
        linear_combination -‹d * e = 1›] at this
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) p := ‹_›
  have hp' := eventually_pow_defined_of_int_shift K (-1) hp (p := p + -1) (by push_cast; rfl)
  have ht := K.ne_zero _ _ hx.self_of_nhds
  have hU := K.ne_zero _ _ hp.self_of_nhds
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have hu := hasDerivAt_linear_ln_monomial K L (a := a) (b := b) (d := 1) hn.self_of_nhds hl.self_of_nhds
  simp only [one_mul] at hu
  have H2 := K.hasDerivAt_comp (f := fun v => a + b * I.ln (c * P.pow v n)) hp.self_of_nhds hu
  have hL := pl.hasDerivAt_pow (e := -(d * f)) (s := 1) K hx.self_of_nhds
    (by simpa using hD.self_of_nhds) (A.ne_zero _ _ hx.self_of_nhds)
  simp only [neg_mul] at hL
  rw [one_add_one_eq_two, pl.one _ hD.self_of_nhds, show 1 - -(d * f * P.pow t m) =
    d * (e + f * P.pow t m) by linear_combination -‹d * e = 1›] at hL
  refine ((((hL.fun_mul H2).mul_const m⁻¹).fun_neg).fun_add
    (H1.const_mul (b * n * p * m⁻¹))).congr_deriv ?_
  rw [sub_eq_add_neg p 1]
  field_simp
  ring

theorem rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors.heads rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors.heads, rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.heads, rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors, Heads.polyLog],
    fun E hE => rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors.heads, rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.heads])))
      (fun z hz => show 1 - z < 1 from by linarith [show 0 < z from hz])⟩

theorem rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors.heads rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors.heads, rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.heads, rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors, Heads.polyLog])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane (x := "x") fun env hcs t hbody e he => by
      have hF := fun e' (hw : containsSubterm e' rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors.body = true) =>
        hbody.mono fun _ hd => (definedWithPowers_of_containsSubterm _ hw).1 hd
      have hn := ne_zero_of_conditionHoldsWithPowers hcs "n" (by simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors])
      have hc : env "c" ≠ 0 := by
        have hval := hF (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (by decide)
        intro h0
        simpa [DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, h0] using hval.self_of_nhds
      have hde := hcs _ (show .eq (.app2 .mul (.var "d") (.var "e")) (.int 1) ∈ rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors.conditions from List.mem_cons_self)
      simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hde
      have hd : env "d" ≠ 0 := left_ne_zero_of_mul (hde ▸ one_ne_zero)
      have hm := ne_zero_of_conditionHoldsWithPowers hcs "m" (by simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors])
      rcases List.mem_pair.1 he with rfl | rfl
      · refine ⟨hF _ (by decide), ?_⟩
        by_cases hf : env "f" = 0
        · exact Or.inr (Eventually.of_forall fun v => by simp [evalWithPowers, hf, hde])
        · have hp := pow_defined_of_definedWithPowers (n := "m") (.var "x") (by decide) (hF _ (by decide))
          have h := (HasNonzeroDerivativeNear.var t).pow hm (by simpa [evalWithPowers] using hp)
          exact Or.inl ((((h.const_mul hf).const_add (env "e")).const_mul hd).congr fun v => by
            simp [evalWithPowers, PowerExtension.complexWithHeads])
      · exact ⟨hF _ (by decide), Or.inl (hasNonzeroDerivativeNear_mul_pow (by decide) (by decide) hc hn (hF _ (by decide)))⟩)
    fun E hE env hcs => (rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (LogDerivativeLaws.complex_away_from_log_cut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors.heads, rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction.heads]))) one_sub_mem_polyLogPlane) env (fun c hc => by
      simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors] at hc
      rcases hc with rfl | rfl <;> exact hcs _ (by simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors]))

/-- Over the reals, only the algebraic requirements remain. -/
def rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors : CalculusRule :=
  { rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:36"
    offCutComplex := []
    conditions := [] }
noncomputable def rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors.heads : List HeadSemantics := rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads

def rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors : CalculusRule :=
  { rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:36"
    conditions := [.ne (.var "n") (.int 0)] }
noncomputable def rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors.heads : List HeadSemantics := rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads

theorem rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (L : LogDerivativeLaws I) (pl :
    PolyLogDerivativeLaws I Lis DLis) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors.conditions rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors.body rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors.result rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, pl.head, pl.dom,
    I.toInt?_eq] at hcs hF ⊢
  generalize env "k" = k, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" =
      n at *
  casesm* _ ∧ _
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined x q := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, e * P.pow x q ∈ DLis := ‹_›
  have ht := K.ne_zero _ _ hq.self_of_nhds
  have hu := hasDerivAt_linear_ln_monomial K L (a := a) (b := b) (d := 1) hn.self_of_nhds hl.self_of_nhds
  simp only [one_mul] at hu
  have hL := pl.hasDerivAt_pow (s := k + -1) K hq.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  refine ⟨by from_hyps, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  have H3 := (hasDerivAt_id' t).fun_mul hL
  refine (((((((hasDerivAt_id' t).const_mul (b * n)).fun_mul hL).fun_neg).fun_add
    (H3.fun_mul hu)).fun_add (H1.const_mul (b * n * q))).fun_add
      ((H2.const_mul q).fun_neg)).congr_deriv ?_
  field_simp
  ring

theorem rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors.heads rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors.heads, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors, Heads.polyLog],
    fun E hE => rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors.heads, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads])))⟩

theorem rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors.heads rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors.heads, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors, Heads.polyLog])
    (fun E _ => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have hn := ne_zero_of_conditionHoldsWithPowers hcs "n" (by simp [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors])
      have hc : env "c" ≠ 0 := by
        have hval := hF (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (by decide)
        intro h0
        simpa [DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, h0] using hval.self_of_nhds
      exact hasNonzeroDerivativeNear_mul_pow (by decide) (by decide) hc hn (hF _ (by decide)))
    fun E hE env hcs => (rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg (LogDerivativeLaws.complex_away_from_log_cut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors.heads, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads])))) env (fun c hc => by
      simp [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors] at hc)

/-- Over the reals, only the algebraic requirements remain. -/
def rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors : CalculusRule :=
  { rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate with
    id := "integration.rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:40"
    offCutComplex := []
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }
noncomputable def rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors.heads : List HeadSemantics := rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.heads

def rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors : CalculusRule :=
  { rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate with
    id := "integration.rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:40"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.var "n") (.int 0)] }
noncomputable def rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors.heads : List HeadSemantics := rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.heads

theorem rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (L : LogDerivativeLaws
    I) (pl : PolyLogDerivativeLaws I Lis DLis) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors.conditions rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors.body
        rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors.result rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors.integrals := by
  intro env hcs t hF
  simp [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    pl.head, pl.dom, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "d" = d, env "m" = m, env "k" = k, env "e" = e, env "q" = q, env "a" = a, env "b" =
      b, env "c" = c, env "n" = n at *
  casesm* _ ∧ _
  have hq : ∀ᶠ x in 𝓝 t, P.powDefined x q := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, P.powDefined x n := ‹_›
  have hl : ∀ᶠ x in 𝓝 t, I.lnDefined (c * P.pow x n) := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, e * P.pow x q ∈ DLis := ‹_›
  have ht := K.ne_zero _ _ hq.self_of_nhds
  have hu := hasDerivAt_linear_ln_monomial K L (a := a) (b := b) (d := 1) hn.self_of_nhds hl.self_of_nhds
  simp only [one_mul] at hu
  have hL := pl.hasDerivAt_pow (s := k + -1) K hq.self_of_nhds hD.self_of_nhds
    (A.ne_zero _ _ hq.self_of_nhds)
  rw [neg_add_cancel_right] at hL
  have hm : m + 1 ≠ 0 := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) m := ‹_›
  have hd : d ≠ 0 := left_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  have hp' : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    eventually_pow_defined_of_int_shift K 1 hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  have hx := right_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)
  have hdt : HasDerivAt (fun v => d * v) d t := by simpa using (hasDerivAt_id' t).const_mul d
  have D1 := K.hasDerivAt_comp_div (f := fun v => d * v) hp'.self_of_nhds hdt
  have hP1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) := by
    simpa using K.pow_add_int _ m 1 (K.ne_zero _ _ hp.self_of_nhds)
  refine (((((((D1.const_mul (b * n)).fun_mul hL).mul_const (((m + 1) ^ 2)⁻¹ *
      d⁻¹)).fun_neg).fun_add
    (((D1.fun_mul hL).fun_mul hu).mul_const ((m + 1)⁻¹ * d⁻¹))).fun_add
      (H1.const_mul (b * n * q * ((m + 1) ^ 2)⁻¹))).fun_add
        ((H2.const_mul (q * (m + 1)⁻¹)).fun_neg)).congr_deriv ?_
  rw [hP1]
  field_simp
  ring

theorem rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors.heads
    rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads, Heads.polyLog],
    fun E hE => rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
        (LogDerivativeLaws.real_with_heads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads])))⟩

theorem rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors.heads
    rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads, Heads.polyLog])
    (fun E _ => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have hn := ne_zero_of_conditionHoldsWithPowers hcs "n" (by simp [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors])
      have hc : env "c" ≠ 0 := by
        have hval := hF (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (by decide)
        intro h0
        simpa [DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads,
          FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, h0] using hval.self_of_nhds
      exact hasNonzeroDerivativeNear_mul_pow (by decide) (by decide) hc hn (hF _ (by decide)))
    fun E hE env hcs => (rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (InterpretationLaws.complex_away_from_log_cut E).alg
      (LogDerivativeLaws.complex_away_from_log_cut E)
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads])))) env (fun c hc => by
      simp [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors] at hc
      exact hcs _ (by simp [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors, hc]))

/-- A sample with a negative half order, at a positive argument. -/
def monomialLogWeightSample {K : Type} [Field K] (s : String) : K :=
  if s = "p" ∨ s = "k" then -(1/2) else 1

theorem rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors_instance_real :
    ∃ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors.heads ∧
      (∀ c ∈ rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors.conditions, ConditionHoldsWithPowers
        (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (monomialLogWeightSample : String → ℝ) c) ∧
      ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update (monomialLogWeightSample : String → ℝ) "x" x) rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors_holds_real.1
  refine ⟨E, hE, ?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors] at hc
    rcases hc with rfl | rfl <;>
      norm_num [ConditionHoldsWithPowers, HasValueOffCuts, DefinedWithPowers, evalWithPowers, monomialLogWeightSample]
  · have hU : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + Real.log x :=
      (show ContinuousAt (fun x : ℝ => 1 + Real.log x) 1 from
        continuousAt_const.add (Real.continuousAt_log (by norm_num))) (Ioi_mem_nhds (by simp))
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num), hU] with x hx0 hu
    change 0 < x at hx0

    have hB : 0 < 1 + x := by linarith
    norm_num [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutRealOrderSelectors, rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction, monomialLogWeightSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
      Real.rpow_one, hx0, ne_of_gt hx0, hB, hu]

theorem rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors_instance_complex :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors.heads ∧
      (∀ c ∈ rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors.conditions, ConditionHoldsWithPrincipalValues
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex (monomialLogWeightSample : String → ℂ) c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors.varyingVariables
        (Function.update (monomialLogWeightSample : String → ℂ) "x" x) rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors_holds_complex.1
  refine ⟨E, hE, ?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors] at hc
    rcases hc with rfl | rfl | rfl <;>
      norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, monomialLogWeightSample]
  · have hX : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hB : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 1 by fun_prop) (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hU : ∀ᶠ x : ℂ in 𝓝 1, 1 + Complex.log x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + Complex.log x) 1 from
        continuousAt_const.add (continuousAt_clog (by simp))) (Complex.isOpen_slitPlane.mem_nhds (by simp))
    filter_upwards [hX, hB, hU] with x hx hb hu
    norm_num [rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReductionWithoutOrderSelectors, rubi03_01_05Rule046LogOfBinomialTimesPowerOfLinearInLogOfXPowerOverXReduction, monomialLogWeightSample, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, Complex.cpow_one, hx, Complex.slitPlane_ne_zero hx, hb, hu, Complex.slitPlane_ne_zero hb]

/-- A sample with a negative half order, at a positive argument. -/
def monomialPolylogSample {K : Type} [Field K] (s : String) : K :=
  if s = "p" ∨ s = "k" then -(1/2) else if s = "e" then 1/2 else 1

theorem rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors_instance_real :
    ∃ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors.heads ∧
      (∀ c ∈ rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors.conditions, ConditionHoldsWithPowers
        (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (monomialPolylogSample : String → ℝ) c) ∧
      ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update (monomialPolylogSample : String → ℝ) "x" x) rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors_holds_real.1
  refine ⟨E, hE, ?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors] at hc
  · have L := PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors.heads, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads]))
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)] with x hx
    have hx0 : 0 < x := hx.1
    have hx2 : x < 2 := hx.2
    have hel : 1/2 * x < (1 : ℝ) := by linarith
    norm_num [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutRealOrderSelectors, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction, monomialPolylogSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
      Real.rpow_one, hx0, ne_of_gt hx0, L.dom, hel]
    exact (L.dom _ _).2 hel

theorem rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors_instance_complex :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors.heads ∧
      (∀ c ∈ rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors.conditions, ConditionHoldsWithPrincipalValues
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex (monomialPolylogSample : String → ℂ) c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors.varyingVariables
        (Function.update (monomialPolylogSample : String → ℂ) "x" x) rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors_holds_complex.1
  refine ⟨E, hE, ?_, ?_⟩
  · intro c hc
    have : c = .ne (.var "n") (.int 0) := List.mem_singleton.1 hc
    subst c
    norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, monomialPolylogSample]
  · have L := PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors.heads, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads]))
    have hX : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hD : ∀ᶠ x : ℂ in 𝓝 1, (1/2 : ℂ) * x ∈ Heads.polyLogPlane := by
      have hC : ContinuousAt (fun x : ℂ => ((1/2 : ℂ) * x).re) 1 := by fun_prop
      filter_upwards [hC (Iio_mem_nhds (show ((1/2 : ℂ) * 1).re < 1 by norm_num [Complex.div_re]))] with x hx
      exact Or.inr hx
    filter_upwards [hX, hD] with x hx hp
    norm_num [rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReductionWithoutOrderSelectors, rubi03_01_05Rule053PolylogOfXPowerTimesLinearInLogOfXPowerReduction, monomialPolylogSample, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, Complex.cpow_one, hx, Complex.slitPlane_ne_zero hx, L.dom, hp]
    exact (L.dom _ _).2 hp

theorem rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors_instance_real :
    ∃ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors.heads ∧
      (∀ c ∈ rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors.conditions, ConditionHoldsWithPowers
        (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (monomialPolylogSample : String → ℝ) c) ∧
      ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update (monomialPolylogSample : String → ℝ) "x" x) rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors_holds_real.1
  refine ⟨E, hE, ?_, ?_⟩
  · intro c hc
    have : c = .ne (.app2 .add (.var "m") (.int 1)) (.int 0) := List.mem_singleton.1 hc
    subst c
    norm_num [ConditionHoldsWithPowers, HasValueOffCuts, DefinedWithPowers, evalWithPowers, monomialPolylogSample]
  · have L := PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads]))
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)] with x hx
    have hx0 : 0 < x := hx.1
    have hx2 : x < 2 := hx.2
    have hel : 1/2 * x < (1 : ℝ) := by linarith
    norm_num [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutRealOrderSelectors, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate, monomialPolylogSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
      Real.rpow_one, hx0, ne_of_gt hx0, L.dom, hel]
    exact (L.dom _ _).2 hel

theorem rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors_instance_complex :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors.heads ∧
      (∀ c ∈ rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors.conditions, ConditionHoldsWithPrincipalValues
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex (monomialPolylogSample : String → ℂ) c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors.varyingVariables
        (Function.update (monomialPolylogSample : String → ℂ) "x" x) rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors_holds_complex.1
  refine ⟨E, hE, ?_, ?_⟩
  · intro c hc
    simp [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors] at hc
    rcases hc with rfl | rfl <;>
      norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, monomialPolylogSample]
  · have L := PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate.heads, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReduction.heads]))
    have hX : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hD : ∀ᶠ x : ℂ in 𝓝 1, (1/2 : ℂ) * x ∈ Heads.polyLogPlane := by
      have hC : ContinuousAt (fun x : ℂ => ((1/2 : ℂ) * x).re) 1 := by fun_prop
      filter_upwards [hC (Iio_mem_nhds (show ((1/2 : ℂ) * 1).re < 1 by norm_num [Complex.div_re]))] with x hx
      exact Or.inr hx
    filter_upwards [hX, hD] with x hx hp
    norm_num [rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerateWithoutOrderSelectors, rubi03_01_05Rule057XPowerTimesPolylogOfXPowerTimesLinearInLogOfXPowerReductionNondegenerate, monomialPolylogSample, HasValueOffCuts, ArgumentsHaveValuesOffCuts, DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, Complex.cpow_one, hx, Complex.slitPlane_ne_zero hx, L.dom, hp]
    exact (L.dom _ _).2 hp
end OSR.Rubi
