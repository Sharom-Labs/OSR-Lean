module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules001To051
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Toolkit.BranchCutDirect
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LogarithmParts
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Integration by parts of two logarithm powers

Both powers can be shifted down by one without restricting their exponents.
The logarithm cuts are local conditions over ℂ, not order comparisons.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def twoLogPowerArgument (c n : String) : Expr := .app2 .mul (.var c) (.pow (.var "x") (.var n))

def twoLogPowerChart (c n : String) : Condition := .or (.ne (.var n) (.int 0))
  (.defined (.pow (.var c) (.app2 .div (.int 1) (.int 2))))

def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders : CalculusRule :=
  { rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders"
    conditions := [twoLogPowerChart "c" "n", twoLogPowerChart "f" "r"]
    offCutComplex := [twoLogPowerArgument "c" "n", twoLogPowerArgument "f" "r"]
    description := "Integrate two logarithm powers by parts without exponent selection orders" }

def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads : List HeadSemantics := []

private theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) (cs : List Condition) :
    ReductionHoldsForAllExponents I P "x" cs rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders.body rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders.result rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders) rfl (by decide) fun env _ x hF => ?_
  simp only [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "d" = d,
      env "e" = e, env "f" = f, env "r" = r, env "q" = q at *
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := r + -1) (r := P.pow x r * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := p + -1)
    (r := P.pow (a + b * I.ln (c * P.pow x n)) p * (a + b * I.ln (c * P.pow x n))⁻¹)
    1 (-1) H3 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hs3 : p + -1 * 1 = p + -1 := by ring
  have hp4 := L.shift (v := d + e * I.ln (f * P.pow x r)) (e := q + -1)
    (r := P.pow (d + e * I.ln (f * P.pow x r)) q * (d + e * I.ln (f * P.pow x r))⁻¹)
    1 (-1) H6 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hs4 : q + -1 * 1 = q + -1 := by ring
  simp only [hs3, hs4, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨⟨H1, H2⟩, H3⟩, ⟨H4, H5⟩, hp4.1⟩, ⟨⟨H1, H2⟩, hp3.1⟩, ⟨H4, H5⟩, H6⟩,
    ⟨⟨⟨⟨H1, H2⟩, H3⟩, ⟨H4, H5⟩, H6⟩, fun _ => FunctionHasDerivativeAt.ln lc H2 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H5 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H1)
  have hx2 : P.pow x r ≠ 0 := (L.pow_ne H4)
  have hn1 : c ≠ 0 := fun h => (lc.ln_ne _ H2) (by linear_combination P.pow x n * h)
  have hn2 : f ≠ 0 := fun h => (lc.ln_ne _ H5) (by linear_combination P.pow x r * h)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hx4 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H3)
  have hx5 : d + e * I.ln (f * P.pow x r) ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow x n = X1 at *
  generalize P.pow x r = X2 at *
  generalize I.ln (c * X1) = X3 at *
  generalize I.ln (f * X2) = X4 at *
  generalize P.pow (a + b * I.ln (c * X1)) p = X5 at *
  generalize P.pow (d + e * I.ln (f * X2)) q = X6 at *
  generalize eD1 : a + b * I.ln (c * X1) = D1 at *
  generalize eD2 : d + e * I.ln (f * X2) = D2 at *
  field_simp
  subst eD1 eD2
  ring

private theorem two_log_chart_slit (E : HeadInterpretation ℂ) (env : String → ℂ) (c n : String)
    (hc : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env (twoLogPowerChart c n)) :
    env n ≠ 0 ∨ env c ∈ Complex.slitPlane := by
  simp [twoLogPowerChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complexWithHeads, Expr.closed] at hc
  refine hc.imp_right fun h => ?_
  rcases h with ⟨k, hk, _⟩ | hs | ⟨_, k, hk⟩
  · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
  · exact hs
  · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact hk)).elim

private theorem two_log_argument_chart (E : HeadInterpretation ℂ) (env : String → ℂ) (c n : String)
    (hc : c ≠ "x") (hn : n ≠ "x") (t : ℂ)
    (hx : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env n))
    (harg : env c * t ^ env n ≠ 0) (hchart : env n ≠ 0 ∨ env c ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) (twoLogPowerArgument c n)) ∧
    (HasNonzeroDerivativeNear t (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) (twoLogPowerArgument c n)) ∨
      ∀ᶠ v in 𝓝 t, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" v) (twoLogPowerArgument c n) ∈ Complex.slitPlane) := by
  refine ⟨hx.mono fun _ h => ⟨trivial, trivial, trivial, Or.inr (by simpa [evalWithPowers, Function.update_of_ne hn] using h)⟩, ?_⟩
  have heval : ∀ v, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) (twoLogPowerArgument c n) = env c * v ^ env n := by
    intro v
    simp [twoLogPowerArgument, evalWithPowers, PowerExtension.complexWithHeads, Function.update_of_ne hc, Function.update_of_ne hn]
  by_cases hN : env n = 0
  · exact Or.inr (Eventually.of_forall fun v => by simpa [heval, hN] using hchart.resolve_left (not_not_intro hN))
  · exact Or.inl ((((HasNonzeroDerivativeNear.var t).pow hN hx).const_mul (left_ne_zero_of_mul harg)).congr heval)

def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionForDefinedRealPowers : CalculusRule :=
  { rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionForDefinedRealPowers"
    conditions := []
    description := "Integrate two logarithm powers by parts wherever the real integrand is defined" }

theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionForDefinedRealPowers_holds_real :
    rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionForDefinedRealPowers.HoldsForAllExponents .real :=
  rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws InterpretationLaws.real LogDerivativeLaws.real []

theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_off_all_cuts :
    rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders.HoldsOffAllCutsWithHeads rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads])
  · intro E _
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF arg ha => ?_
    simp only [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact two_log_argument_chart E env "c" "n" (by decide) (by decide) t
        (hF.mono fun _ h => h.1.1.2.2.1.2.2.2.resolve_left (by simp [Expr.closed]))
        hF.self_of_nhds.1.1.2.2.2 (two_log_chart_slit E env _ _ (hc _ List.mem_cons_self))
    · exact two_log_argument_chart E env "f" "r" (by decide) (by decide) t
        (hF.mono fun _ h => h.2.1.2.2.1.2.2.2.resolve_left (by simp [Expr.closed]))
        hF.self_of_nhds.2.1.2.2.2 (two_log_chart_slit E env _ _ (hc _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · intro E _
    exact rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) _

open OSR.Calculus in
/-- `rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders.withConstantsOffCut with id := "integration.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut" }

/-- The heads of `rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut`. -/
noncomputable def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads

theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrdersWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders.heads]) rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders_holds_off_all_cuts

def twoLogPowerSample {F : Type} [Field F] (k : String) : F :=
  if k = "p" ∨ k = "q" then 1 / 2 else if k = "n" ∨ k = "r" then 0 else 1

def TwoLogPowerInstance {F : Type} [Field F] (I : FieldInterpretation F) (P : PowerExtension I) (rule : CalculusRule) : Prop :=
  (∀ c ∈ rule.conditions, ConditionHoldsWithPowers I P twoLogPowerSample c) ∧
    DefinedWithPowers I P (Function.update twoLogPowerSample "x" 1) (undefinedOnBranchCutsOf rule.body rule.offCutComplex)

theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionForDefinedRealPowers_instance :
    TwoLogPowerInstance FieldInterpretation.real PowerExtension.real rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionForDefinedRealPowers := by
  norm_num [TwoLogPowerInstance, twoLogPowerSample, undefinedOnBranchCutsOf,
    rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionForDefinedRealPowers, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Expr.closed]

theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders_instance :
    TwoLogPowerInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders := by
  norm_num [TwoLogPowerInstance, twoLogPowerSample, undefinedOnBranchCutsOf,
    rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionWithoutSelectionOrders, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, twoLogPowerArgument, twoLogPowerChart,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed]

/-! ## Constant factors across the logarithm cut -/

def twoLogPowerCoefficient (b n p : String) : Expr := .app2 .mul (.app2 .mul (.var b) (.var n)) (.var p)

def twoLogPowerConstant (b n p : String) : Condition := .eq (twoLogPowerCoefficient b n p) (.int 0)

def twoLogPowerFactor (a b c n : String) (p : Expr) : Expr :=
  .pow (.app2 .add (.var a) (.app2 .mul (.var b) (.app1 .ln (twoLogPowerArgument c n)))) p

def twoLogPowerBoundary : Expr := .app2 .mul (.var "x")
  (.app2 .mul (twoLogPowerFactor "a" "b" "c" "n" (.var "p")) (twoLogPowerFactor "d" "e" "f" "r" (.var "q")))

private theorem two_log_factor_constant (a b c n p : ℂ) (h : (b = 0 ∨ n = 0) ∨ p = 0) (v t : ℂ) :
    (a + b * Complex.log (c * v ^ n)) ^ p = (a + b * Complex.log (c * t ^ n)) ^ p := by
  rcases h with (hb | hn) | hp <;> simp [*]

private theorem two_log_factor_derivative (a b c n p t : ℂ)
    (ht : PowerExtension.complex.powDefined t n)
    (hL : c * t ^ n ∈ Complex.slitPlane)
    (hP : PowerExtension.complex.powDefined (a + b * Complex.log (c * t ^ n)) p) :
    HasDerivAt (fun v : ℂ => (a + b * Complex.log (c * v ^ n)) ^ p)
      (b * n * p * (a + b * Complex.log (c * t ^ n)) ^ (p + -1) / t) t := by
  have K := PowerDerivativeLaws.complex
  have h0 := Complex.slitPlane_ne_zero hL
  have hc := left_ne_zero_of_mul h0
  have hy := right_ne_zero_of_mul h0
  have hh := (Complex.hasDerivAt_log hL).comp t ((K.hasDerivAt_pow_div ht).const_mul c)
  refine (K.hasDerivAt_comp_div (f := fun v => a + b * Complex.log (c * v ^ n)) hP (hh.const_mul b |>.const_add a)).congr_deriv ?_
  have hp : (a + b * Complex.log (c * t ^ n)) ^ (p + -1) =
      (a + b * Complex.log (c * t ^ n)) ^ p / (a + b * Complex.log (c * t ^ n)) :=
    K.pow_add_neg_one p (K.ne_zero _ _ hP)
  simp only [PowerExtension.complex, hp]
  field_simp

def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower : CalculusRule :=
  { rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower"
    conditions := [twoLogPowerConstant "b" "n" "p", twoLogPowerChart "f" "r"]
    offCutComplex := [twoLogPowerArgument "f" "r"]
    result := .app2 .sub twoLogPowerBoundary (.app2 .mul (twoLogPowerCoefficient "e" "r" "q") (.var "I1"))
    integrals := [("I1", .app2 .mul (twoLogPowerFactor "a" "b" "c" "n" (.var "p")) (twoLogPowerFactor "d" "e" "f" "r" (.app2 .add (.var "q") (.int (-1)))))]
    description := "Integrate two logarithm powers by parts when the first power is constant" }

def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower.heads : List HeadSemantics := []

theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower_holds_off_all_cuts :
    rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower.HoldsOffAllCutsWithHeads rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower.heads])
  · intro E _
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF arg ha => ?_
    obtain rfl := List.mem_singleton.1 ha
    exact two_log_argument_chart E env "f" "r" (by decide) (by decide) t
      (hF.mono fun _ h => h.2.1.2.2.1.2.2.2.resolve_left (by simp [Expr.closed]))
      hF.self_of_nhds.2.1.2.2.2 (two_log_chart_slit E env _ _ (hc _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · intro E _ env hc t hF
    have hS := (hF.self_of_nhds.2 _ List.mem_cons_self).2
    have hB := hF.mono fun _ hv => hv.1
    clear hF
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, twoLogPowerBoundary,
      twoLogPowerFactor, twoLogPowerConstant, twoLogPowerCoefficient, twoLogPowerArgument,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues,
      PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hc hB hS ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "n" = n, env "r" = r, env "p" = p, env "q" = q at *
    obtain ⟨hconst, _⟩ := hc
    obtain ⟨⟨⟨hX, hLogX⟩, hP⟩, ⟨hY, hLogY⟩, hQ⟩ := hB
    have K := PowerDerivativeLaws.complex
    have hShift := hQ.mono fun _ hv => K.defined_of_eq_add_int (-1) hv
      (by push_cast; ring : q + -1 = q + ((-1 : ℤ) : ℂ))
    refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
    have hMoving := two_log_factor_derivative d e f r q t hY.self_of_nhds hS hQ.self_of_nhds
    have hConst := hasDerivAt_const t ((a + b * Complex.log (c * t ^ n)) ^ p)
    have h := (((hasDerivAt_id' t).fun_mul (hConst.fun_mul hMoving)).fun_sub
      (hΦ.const_mul (e * r * q)))
    refine hasDerivAt_congr_of_forall_eq h (fun v => ?_) ?_
    · rw [two_log_factor_constant a b c n p hconst v t]
    · have ht0 := K.ne_zero _ _ hX.self_of_nhds
      simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul]
      field_simp
      ring

open OSR.Calculus in
/-- `rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPowerWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower.withConstantsOffCut with id := "integration.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPowerWithConstantsOffCut" }

/-- The heads of `rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPowerWithConstantsOffCut`. -/
noncomputable def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPowerWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower.heads

theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPowerWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPowerWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPowerWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower.heads]) rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower_holds_off_all_cuts

def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower : CalculusRule :=
  { rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower"
    conditions := [twoLogPowerConstant "e" "r" "q", twoLogPowerChart "c" "n"]
    offCutComplex := [twoLogPowerArgument "c" "n"]
    result := .app2 .sub twoLogPowerBoundary (.app2 .mul (twoLogPowerCoefficient "b" "n" "p") (.var "I2"))
    integrals := [("I2", .app2 .mul (twoLogPowerFactor "a" "b" "c" "n" (.app2 .add (.var "p") (.int (-1)))) (twoLogPowerFactor "d" "e" "f" "r" (.var "q")))]
    description := "Integrate two logarithm powers by parts when the second power is constant" }

def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower.heads : List HeadSemantics := []

theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower_holds_off_all_cuts :
    rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower.HoldsOffAllCutsWithHeads rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower.heads])
  · intro E _
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF arg ha => ?_
    obtain rfl := List.mem_singleton.1 ha
    exact two_log_argument_chart E env "c" "n" (by decide) (by decide) t
      (hF.mono fun _ h => h.1.1.2.2.1.2.2.2.resolve_left (by simp [Expr.closed]))
      hF.self_of_nhds.1.1.2.2.2 (two_log_chart_slit E env _ _ (hc _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · intro E _ env hc t hF
    have hS := (hF.self_of_nhds.2 _ List.mem_cons_self).2
    have hB := hF.mono fun _ hv => hv.1
    clear hF
    simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, twoLogPowerBoundary,
      twoLogPowerFactor, twoLogPowerConstant, twoLogPowerCoefficient, twoLogPowerArgument,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues,
      PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hc hB hS ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "n" = n, env "r" = r, env "p" = p, env "q" = q at *
    obtain ⟨hconst, _⟩ := hc
    obtain ⟨⟨⟨hX, hLogX⟩, hP⟩, ⟨hY, hLogY⟩, hQ⟩ := hB
    have K := PowerDerivativeLaws.complex
    have hShift := hP.mono fun _ hv => K.defined_of_eq_add_int (-1) hv
      (by push_cast; ring : p + -1 = p + ((-1 : ℤ) : ℂ))
    refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
    have hMoving := two_log_factor_derivative a b c n p t hX.self_of_nhds hS hP.self_of_nhds
    have hConst := hasDerivAt_const t ((d + e * Complex.log (f * t ^ r)) ^ q)
    have h := (((hasDerivAt_id' t).fun_mul (hMoving.fun_mul hConst)).fun_sub
      (hΦ.const_mul (b * n * p)))
    refine hasDerivAt_congr_of_forall_eq h (fun v => ?_) ?_
    · rw [two_log_factor_constant d e f r q hconst v t]
    · have ht0 := K.ne_zero _ _ hX.self_of_nhds
      simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul]
      field_simp
      ring

open OSR.Calculus in
/-- `rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPowerWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower.withConstantsOffCut with id := "integration.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPowerWithConstantsOffCut" }

/-- The heads of `rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPowerWithConstantsOffCut`. -/
noncomputable def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPowerWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower.heads

theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPowerWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPowerWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPowerWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower.heads]) rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower_holds_off_all_cuts

def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantLogPowers : CalculusRule :=
  { rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantLogPowers"
    shape := .antideriv
    conditions := [twoLogPowerConstant "b" "n" "p", twoLogPowerConstant "e" "r" "q"]
    result := twoLogPowerBoundary
    integrals := []
    description := "Integrate two constant logarithm powers, including on both cuts" }

theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantLogPowers_holds_complex :
    rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantLogPowers.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  simp [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantLogPowers, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, twoLogPowerBoundary,
    twoLogPowerFactor, twoLogPowerConstant, twoLogPowerCoefficient, twoLogPowerArgument,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "r" = r, env "p" = p, env "q" = q at *
  refine ⟨hF, hasDerivAt_congr_of_forall_eq ((hasDerivAt_id' t).mul_const
    (((a + b * Complex.log (c * t ^ n)) ^ p) * ((d + e * Complex.log (f * t ^ r)) ^ q))) (fun v => ?_) (by simp)⟩
  rw [two_log_factor_constant a b c n p hc.1 v t, two_log_factor_constant d e f r q hc.2 v t]

def twoLogPowerFirstCutSample (k : String) : ℂ :=
  if k = "c" then -1 else if k = "b" then 0 else twoLogPowerSample k

theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower_instance :
    (∀ c ∈ rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex twoLogPowerFirstCutSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update twoLogPowerFirstCutSample "x" 1)
      (undefinedOnBranchCutsOf rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower.body rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower.offCutComplex) := by
  norm_num [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantFirstLogPower, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, twoLogPowerFirstCutSample,
    twoLogPowerSample, twoLogPowerConstant, twoLogPowerCoefficient, twoLogPowerChart, twoLogPowerArgument,
    undefinedOnBranchCutsOf, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed]

def twoLogPowerSecondCutSample (k : String) : ℂ :=
  if k = "f" then -1 else if k = "e" then 0 else twoLogPowerSample k

theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower_instance :
    (∀ c ∈ rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex twoLogPowerSecondCutSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update twoLogPowerSecondCutSample "x" 1)
      (undefinedOnBranchCutsOf rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower.body rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower.offCutComplex) := by
  norm_num [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantSecondLogPower, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, twoLogPowerSecondCutSample,
    twoLogPowerSample, twoLogPowerConstant, twoLogPowerCoefficient, twoLogPowerChart, twoLogPowerArgument,
    undefinedOnBranchCutsOf, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed]

def twoLogPowerBothCutSample (k : String) : ℂ :=
  if k = "c" ∨ k = "f" then -1 else if k = "b" ∨ k = "e" then 0 else twoLogPowerSample k

theorem rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantLogPowers_instance :
    (∀ c ∈ rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantLogPowers.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex twoLogPowerBothCutSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update twoLogPowerBothCutSample "x" 1)
      (undefinedOnBranchCutsOf rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantLogPowers.body rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantLogPowers.offCutComplex) := by
  norm_num [rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionConstantLogPowers, rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReduction, twoLogPowerBothCutSample,
    twoLogPowerSample, twoLogPowerConstant, twoLogPowerCoefficient, twoLogPowerChart, twoLogPowerArgument,
    undefinedOnBranchCutsOf, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed]

end OSR.Rubi
