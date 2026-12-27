module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_04.ProofsWeightedLogBinomialOrders
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Raise the affine weight of a logarithm power

The boundary term differentiates to the original integrand minus two correction
terms. The first correction vanishes when `m + q + 2 = 0`; the second lowers
`p` by one. The denominators are independent of the selection orders.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def affineWeightLogDenominator : Condition :=
  .ne (.app2 .mul (.var "d") (.app2 .add (.var "q") (.int 1))) (.int 0)

def rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders : CalculusRule :=
  { rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0), affineWeightLogDenominator, binomialWeightLogChart]
    description := "Raise the affine weight when the first correction vanishes" }

def rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads : List HeadSemantics := []

def rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders : CalculusRule :=
  { rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders"
    conditions := [affineWeightLogDenominator, binomialWeightLogChart]
    description := "Raise the affine weight with both correction terms" }

def rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads : List HeadSemantics := []

private theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.conditions
      rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.body rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.result
      rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, affineWeightLogDenominator, Expr.closed, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, hn3, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hf0 := left_ne_zero_of_mul hba0
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v)
    hd1.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow v n)) hbe.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = P.pow (a + b * I.ln (c * P.pow t n))
    p / (a + b * I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (d + e * t) (q + 1) = W3 at *
  generalize P.pow (f * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W5 at *
  generalize P.pow (f * t) m = W6 at *
  generalize P.pow t n = W7 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t = z2 at *
  generalize hz5 : a + b * ln1 = z5 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp [hn3.1, hn3.2]
  subst hw1 hz2 hz5
  grind

private theorem rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.conditions rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.body rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.result rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, affineWeightLogDenominator, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨Hdn, _⟩ := hc
  obtain ⟨Hd, Hq⟩ := mul_ne_zero_iff.mp Hdn
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f
      * x) (m) * (f * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := q + 1) (r := P.pow (d + e * x) q * (d + e
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f
      * x) (m)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := q + 1 + -1) (r := P.pow (d + e * x) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := p + -1)
    (r := P.pow (a + b * I.ln (c * P.pow x n)) p * (a + b * I.ln (c * P.pow x n))⁻¹)
    1 (-1) H11 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 : p + -1 * 1 = p + -1 := by ring
  simp only [hp7, hp6.2]
  have Hf := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hn2 : d * f * (q + 1) ≠ 0 := mul_ne_zero (mul_ne_zero Hd Hf) Hq
  refine ⟨⟨⟨⟨H7, hp2.1⟩, ⟨H9, H10⟩, H11⟩, ⟨H7, hp2.1⟩, ⟨H9, H10⟩, hp6.1⟩,
    ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩, ⟨H9, H10⟩, H11⟩, hn2⟩, Hdn⟩, Hdn⟩,
    fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hc0 : c ≠ 0 := left_ne_zero_of_mul (lc.ln_ne _ H10)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (d + e * x) q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (f * x) (m) = X3 at *
  generalize I.ln (c * X2) = X4 at *
  generalize P.pow (a + b * I.ln (c * X2)) p = X5 at *
  generalize eD1 : a + b * I.ln (c * X2) = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp [hc0]
  subst eD1 eD2
  ring

private theorem affine_weight_log_cut_thin (E : HeadInterpretation ℂ) (cs : List Condition)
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

private theorem affine_weight_log_chart_slit (E : HeadInterpretation ℂ) (env : String → ℂ)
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

theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_real :
    rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads], fun E _ =>
    rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_off_all_cuts :
    rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.HoldsOffAllCutsWithHeads rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads])
  · intro E _
    refine affine_weight_log_cut_thin E _ _ (fun env x h => ?_) fun env hc =>
      affine_weight_log_chart_slit E env (hc _ (by simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders]))
    exact ⟨h.2.1.2.2.1.2.2.2.resolve_left (by simp [Expr.closed]), h.2.1.2.2.2⟩
  · intro E _
    exact rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.withConstantsOffCut with id := "integration.rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads

theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads]) rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_off_all_cuts

theorem rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_real :
    rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.HoldsForAllExponentsWithHeads rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads], fun E _ =>
    rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_off_all_cuts :
    rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.HoldsOffAllCutsWithHeads rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads])
  · intro E _
    refine affine_weight_log_cut_thin E _ _ (fun env x h => ?_) fun env hc =>
      affine_weight_log_chart_slit E env (hc _ (by simp [rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders]))
    exact ⟨h.2.1.2.2.1.2.2.2.resolve_left (by simp [Expr.closed]), h.2.1.2.2.2⟩
  · intro E _
    exact rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.withConstantsOffCut with id := "integration.rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut" }

/-- The heads of `rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut`. -/
noncomputable def rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads

theorem rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads]) rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_off_all_cuts

def balancedWeightLogSample {F : Type} [Field F] (k : String) : F :=
  if k = "m" then -(5 / 2) else if k = "q" ∨ k = "p" then 1 / 2 else if k = "n" then 0 else 1

def BalancedWeightLogInstance {F : Type} [Field F] (I : FieldInterpretation F) (P : PowerExtension I)
    (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P balancedWeightLogSample c) ∧
    DefinedWithPowers I P (Function.update balancedWeightLogSample "x" 1) (undefinedOnBranchCutsOf r.body r.offCutComplex)

theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_instance :
    BalancedWeightLogInstance FieldInterpretation.real PowerExtension.real rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders ∧
    BalancedWeightLogInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders := by
  constructor <;> norm_num [BalancedWeightLogInstance, balancedWeightLogSample, undefinedOnBranchCutsOf,
    rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, affineWeightLogDenominator,
    binomialWeightLogChart, binomialWeightLogArgument, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, PowerExtension.real,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed]

theorem rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders_instance :
    BalancedWeightLogInstance FieldInterpretation.real PowerExtension.real rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders ∧
    BalancedWeightLogInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders := by
  constructor <;> norm_num [BalancedWeightLogInstance, balancedWeightLogSample, undefinedOnBranchCutsOf,
    rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, affineWeightLogDenominator,
    binomialWeightLogChart, binomialWeightLogArgument, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, PowerExtension.real,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed]

end OSR.Rubi
