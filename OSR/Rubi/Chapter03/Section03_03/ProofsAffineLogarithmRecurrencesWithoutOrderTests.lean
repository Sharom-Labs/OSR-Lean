module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_03.ProofsRules010To013OfLinearPower
public import OSR.Toolkit.AffinePowerLogCut
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Arbitrary log powers in affine integration by parts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts : CalculusRule := { rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction with
    id := "integration.rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts"
    conditions := [.ne (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int 0), affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart]
    offCutComplex := [affinePowerLogArgument] }

def rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads : List HeadSemantics := []

private theorem rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.conditions rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.body rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.result rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts, rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨hdiv, _⟩ := hc
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := q + 1) (r := P.pow (f + g
      * x) q * (f + g * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := q + 1 + -1) (r := P.pow (f + g
      * x) q) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := p + -1) (r := P.pow (a + b * I.ln (c * P.pow (d + e
      * x) n)) p * (a + b * I.ln (c * P.pow (d + e * x) n))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := p + -1
      * 1) (r := P.pow (a + b * I.ln (c * P.pow (d + e * x) n)) p * (a + b * I.ln (c
      * P.pow (d + e * x) n))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2]
  have hg0 := left_ne_zero_of_mul hdiv
  have hn2 := hdiv
  refine ⟨⟨⟨hp1.1, ⟨H11, H12⟩, hp5.1⟩, (L.pow.ne_zero _ _ H11)⟩, ⟨⟨⟨⟨hp1.1, ⟨H11, H12⟩, H13⟩, hn2⟩,
      hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H12 rfl⟩, ?_⟩
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H12)
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H11)
  have hx2 : a + b * I.ln (c * P.pow (d + e * x) n) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn3 := right_ne_zero_of_mul hdiv
  generalize P.pow (f + g * x) q = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize P.pow (a + b * X3) p = X4 at *
  generalize eD1 : a + b * X3 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : q + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_real :
    rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads], fun E _ =>
    rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_off_all_cuts :
    rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.HoldsOffAllCutsWithHeads rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads])
  · intro E _
    exact affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts])
      (by simp [rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts])
  · intro E _
    exact rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E)

open OSR.Calculus in
/-- `rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.withConstantsOffCut with id := "integration.rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads

theorem rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderChartsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts.heads]) rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionWithLogarithmOrderCharts_holds_off_all_cuts

def rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts : CalculusRule := { rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate with
    id := "integration.rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts"
    conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "n") (.int 0)]
    offCutComplex := [affinePowerLogArgument] }

def rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads : List HeadSemantics := []

private theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.conditions
      rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.body rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.result
      rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts, rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, -, -⟩ := hcs
  have hn6 := hn2
  have hn7 := hn4
  have hn8 := hn5
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => f + g * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow (d + e * v) n)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v) n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => d + e * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + 1) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p * (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f + g * t) (q + (-1)) = P.pow (f + g * t) q / (f + g * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * t) (q + (-1)) = W3 at *
  generalize P.pow (f + g * t) q = W4 at *
  generalize P.pow (d + e * t) n = W5 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz4
  grind

theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts_holds_real :
    rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads], fun E _ =>
    rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts_holds_complex :
    rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads .complex := .of_off_all_cuts (by decide) <| by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts.heads])
  · intro E _
    exact branchCutsAreThin_of_moves (by decide)
  · intro E _
    exact rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyWithLogarithmOrderCharts_holds_of_laws _ _ ((InterpretationLaws.complex_away_from_log_cut E).pow)
      (LogDerivativeLaws.complex_away_from_log_cut E)

def rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts : CalculusRule := { rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate with
    id := "integration.rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts"
    conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "n") (.int 0)]
    offCutComplex := [affinePowerLogArgument] }

def rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads : List HeadSemantics := []

private theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.conditions
      rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.body rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.result
      rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts, rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, -, -⟩ := hcs
  have hn6 := hn2
  have hn7 := hn4
  have hn8 := hn5
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => f + g * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow (d + e * v) n)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v) n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => d + e * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + 1) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p * (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f + g * t) (q + (-1)) = P.pow (f + g * t) q / (f + g * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * t) (q + (-1)) = W3 at *
  generalize P.pow (f + g * t) q = W4 at *
  generalize P.pow (d + e * t) n = W5 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz4
  grind

theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts_holds_real :
    rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads], fun E _ =>
    rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts_holds_complex :
    rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.HoldsForAllExponentsWithHeads rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads .complex := .of_off_all_cuts (by decide) <| by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts.heads])
  · intro E _
    exact branchCutsAreThin_of_moves (by decide)
  · intro E _
    exact rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateWithLogarithmOrderCharts_holds_of_laws _ _ ((InterpretationLaws.complex_away_from_log_cut E).pow)
      (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
