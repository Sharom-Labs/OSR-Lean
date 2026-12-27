module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Raise the binomial exponent of a weighted logarithm

Integration by parts uses the exponent shifts by one and the nonzero
coefficient denominators. No integrality or comparison between orders is needed.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A constant logarithm is in the off-cut chart precisely when its argument is in the slit plane. -/
def binomialWeightLogChart : Condition := .or (.ne (.var "n") (.int 0))
  (.defined (.pow (.var "c") (.app2 .div (.int 1) (.int 2))))

abbrev binomialWeightLogArgument : Expr := .app2 .mul (.var "c") (.pow (.var "x") (.var "n"))

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders : CalculusRule :=
  { rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders"
    conditions := [.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0), binomialWeightLogChart]
    offCutComplex := [binomialWeightLogArgument]
    result := rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy.result
    description := "Raise the binomial weight order with a nonzero coefficient denominator" }

def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders : CalculusRule :=
  { rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders with
    id := "integration.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders"
    legacyId := rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05.legacyId
    provenance := rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05.provenance }

def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders : CalculusRule :=
  { rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders with
    id := "integration.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders"
    legacyId := rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy.legacyId
    provenance := rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy.provenance }

def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders : CalculusRule :=
  { rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders with
    id := "integration.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders"
    legacyId := rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8.legacyId
    provenance := rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8.provenance }

def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads : List HeadSemantics := []
def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads : List HeadSemantics := []
def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders.heads : List HeadSemantics := []
def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders.heads : List HeadSemantics := []

def rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders : CalculusRule :=
  { rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders"
    conditions := [.ne (.app2 .mul (.var "d") (.app2 .add (.var "q") (.int 1))) (.int 0), binomialWeightLogChart]
    offCutComplex := [binomialWeightLogArgument]
    description := "Raise the binomial weight order with a nonzero coefficient denominator" }

def rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders : CalculusRule :=
  { rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders with
    id := "integration.rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders"
    legacyId := rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05.legacyId
    provenance := rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05.provenance }

def rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads : List HeadSemantics := []
def rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads : List HeadSemantics := []

private theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.conditions
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.body rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.result
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨⟨hn1, hn2⟩, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hba0
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v)
    hd2.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    c)).const_mul b).const_add a)).mul_const (e * (q + 1))⁻¹).fun_add
    ((h1.const_mul (f * (e * (q + 1))⁻¹)).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t = z2 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

private theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.conditions
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.body rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.result
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨⟨hn1, hn2⟩, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hba0
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

private theorem binomial_weight_log_cut_thin (E : HeadInterpretation ℂ) (cs : List Condition)
    (body : Expr)
    (hpow : ∀ (env : String → ℂ) (v : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) body →
        (PowerExtension.complexWithHeads E).powDefined v (env "n") ∧ (env "c" * v ^ env "n") ≠ 0)
    (hcs : ∀ env : String → ℂ,
      (∀ d ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env d) → env "n" ≠ 0 ∨ env "c" ∈ Complex.slitPlane) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs body [binomialWeightLogArgument] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF d hd => ?_
  obtain rfl := List.mem_singleton.1 hd
  have hn := hF.mono fun v h => (hpow env v h).1
  have harg := hF.mono fun v h => (hpow env v h).2
  refine ⟨hn.mono fun _ h => ⟨trivial, trivial, trivial, Or.inr h⟩, ?_⟩
  have heval : ∀ v, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) binomialWeightLogArgument = env "c" * v ^ env "n" := by
    intro v
    simp [binomialWeightLogArgument, evalWithPowers, PowerExtension.complexWithHeads]
  by_cases hN : env "n" = 0
  · have hC := (hcs env hc).resolve_left (not_not_intro hN)
    exact Or.inr (Eventually.of_forall fun v => by simpa [heval, hN] using hC)
  · have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul harg.self_of_nhds
    exact Or.inl ((((HasNonzeroDerivativeNear.var t).pow hN hn).const_mul hc0).congr heval)

private theorem binomial_weight_log_chart_slit (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hc : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env binomialWeightLogChart) :
    env "n" ≠ 0 ∨ env "c" ∈ Complex.slitPlane := by
  simp [binomialWeightLogChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complexWithHeads, Expr.closed] at hc
  refine hc.imp_right fun h => ?_
  rcases h with ⟨k, hk, _⟩ | hs | ⟨_, k, hk⟩
  · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
  · exact hs
  · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact hk)).elim

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_real :
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads], fun E _ =>
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_off_all_cuts :
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.HoldsOffAllCutsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads])
  · intro E _
    refine binomial_weight_log_cut_thin E _ _ (fun env x h => ?_) fun env hc =>
      binomial_weight_log_chart_slit E env (hc _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact ⟨h.2.2.2.1.2.2.2.resolve_left (by simp [Expr.closed]), h.2.2.2.2⟩
  · intro E _
    exact rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.withConstantsOffCut with id := "integration.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads]) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_off_all_cuts

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders_holds_real :
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads .real :=
  rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_real

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders_holds_off_all_cuts :
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.HoldsOffAllCutsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads .complex :=
  rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_off_all_cuts

open OSR.Calculus in
/-- `rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrdersWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.withConstantsOffCut with id := "integration.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrdersWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrdersWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrdersWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrdersWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrdersWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrdersWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads]) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders_holds_off_all_cuts

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders_holds_real :
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders.heads .real :=
  rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_real

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders_holds_off_all_cuts :
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders.HoldsOffAllCutsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders.heads .complex :=
  rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_off_all_cuts

open OSR.Calculus in
/-- `rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrdersWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders.withConstantsOffCut with id := "integration.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrdersWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrdersWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrdersWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders.heads

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrdersWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrdersWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrdersWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders.heads]) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders_holds_off_all_cuts

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders_holds_real :
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders.heads .real :=
  rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_real

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders_holds_off_all_cuts :
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders.HoldsOffAllCutsWithHeads rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders.heads .complex :=
  rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_off_all_cuts

open OSR.Calculus in
/-- `rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrdersWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders.withConstantsOffCut with id := "integration.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrdersWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrdersWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrdersWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders.heads

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrdersWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrdersWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrdersWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders.heads]) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders_holds_off_all_cuts

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_real :
    rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads], fun E _ =>
    rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_off_all_cuts :
    rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.HoldsOffAllCutsWithHeads rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads])
  · intro E _
    refine binomial_weight_log_cut_thin E _ _ (fun env x h => ?_) fun env hc =>
      binomial_weight_log_chart_slit E env (hc _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact ⟨h.2.2.2.1.2.2.2.resolve_left (by simp [Expr.closed]), h.2.2.2.2⟩
  · intro E _
    exact rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.withConstantsOffCut with id := "integration.rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders.heads]) rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_off_all_cuts

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders_holds_real :
    rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads .real :=
  rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_real

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders_holds_off_all_cuts :
    rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.HoldsOffAllCutsWithHeads rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads .complex :=
  rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_off_all_cuts

open OSR.Calculus in
/-- `rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrdersWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.withConstantsOffCut with id := "integration.rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrdersWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrdersWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrdersWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrdersWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrdersWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrdersWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders.heads]) rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders_holds_off_all_cuts

/-- Fractional binomial order and zero monomial and logarithm orders. -/
def weightedLogBinomialSample {F : Type} [Field F] (k : String) : F :=
  if k = "q" then -(3 / 4) else if k = "m" ∨ k = "n" then 0 else 1

/-- The sample is in the chart and gives a defined integrand at `x=1`. -/
def WeightedLogBinomialInstance {F : Type} [Field F] (I : FieldInterpretation F) (P : PowerExtension I)
    (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P weightedLogBinomialSample c) ∧
    DefinedWithPowers I P (Function.update weightedLogBinomialSample "x" 1) (undefinedOnBranchCutsOf r.body r.offCutComplex)

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_instance :
    WeightedLogBinomialInstance FieldInterpretation.real PowerExtension.real rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders ∧
    WeightedLogBinomialInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders := by
  constructor <;> norm_num [WeightedLogBinomialInstance, weightedLogBinomialSample, undefinedOnBranchCutsOf,
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart, binomialWeightLogArgument,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.complex, PowerExtension.real, PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed]

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders_instance :
    WeightedLogBinomialInstance FieldInterpretation.real PowerExtension.real rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders ∧
    WeightedLogBinomialInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders := by
  exact rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_instance

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders_instance :
    WeightedLogBinomialInstance FieldInterpretation.real PowerExtension.real rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders ∧
    WeightedLogBinomialInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyWithoutSelectionOrders := by
  exact rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_instance

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders_instance :
    WeightedLogBinomialInstance FieldInterpretation.real PowerExtension.real rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders ∧
    WeightedLogBinomialInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8WithoutSelectionOrders := by
  exact rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_instance

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_instance :
    WeightedLogBinomialInstance FieldInterpretation.real PowerExtension.real rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders ∧
    WeightedLogBinomialInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders := by
  constructor <;> norm_num [WeightedLogBinomialInstance, weightedLogBinomialSample, undefinedOnBranchCutsOf,
    rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, binomialWeightLogChart, binomialWeightLogArgument,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.complex, PowerExtension.real, PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed]

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders_instance :
    WeightedLogBinomialInstance FieldInterpretation.real PowerExtension.real rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders ∧
    WeightedLogBinomialInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05WithoutSelectionOrders := by
  exact rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutSelectionOrders_instance

end OSR.Rubi
