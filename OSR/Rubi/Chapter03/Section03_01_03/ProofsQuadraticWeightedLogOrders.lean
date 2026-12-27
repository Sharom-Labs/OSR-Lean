module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
import Mathlib.Data.String.Basic
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Quadratic weights times a logarithm

The two reductions are integrations by parts. They differ in the power of the
quadratic in the explicit term; the only real parameter tests keep its coefficient defined.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A constant logarithm is in the off-cut chart precisely when its argument is in the slit plane. -/
def quadraticLogChart : Condition := .or (.ne (.var "n") (.int 0))
  (.defined (.pow (.var "c") (.app2 .div (.int 1) (.int 2))))

abbrev quadraticLogArgument : Expr := .app2 .mul (.var "c") (.pow (.var "x") (.var "n"))

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests : CalculusRule :=
  { rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests"
    conditions := [.ne (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int 0)]
    offCutComplex := []
    description := "Reduce the quadratic weight without a selection order test" }

def rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut : CalculusRule :=
  { rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests with
    id := "integration.rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut"
    conditions := rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests.conditions ++ [quadraticLogChart]
    offCutComplex := [quadraticLogArgument] }

def rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads : List HeadSemantics := []

def rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests : CalculusRule :=
  { rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests"
    conditions := [.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
    offCutComplex := []
    description := "Reduce the quadratic weight without a selection order test" }

def rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut : CalculusRule :=
  { rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests with
    id := "integration.rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut"
    conditions := rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests.conditions ++ [quadraticLogChart]
    offCutComplex := [quadraticLogArgument] }

def rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads : List HeadSemantics := []

private theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests_holds_of_laws {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests.conditions rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests.body rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests.result rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hF
  have hp1 := L.shift (v := d + e * x ^ 2) (e := q + -1) (r := P.pow (d + e * x ^ 2) q *
      (d + e * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x ^ 2) (e := q + -1 * 1) (r := P.pow (d + e * x ^ 2) q *
      (d + e * x ^ 2)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : 2 * q + 1 ≠ 0 := hc
  have hn2 : 2 * q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨H1, hp3.1, H2, H3⟩, ⟨⟨⟨⟨⟨H1, H2, H3⟩, hn2⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H3 rfl⟩,
      ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H2)
  have hn3 : c ≠ 0 := fun h => (lc.ln_ne _ H3) (by linear_combination P.pow x n * h)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hx3 : d + e * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H1)
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : 2 * q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

private theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests.conditions
      rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests.body rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests.result
      rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests.integrals := by
  intro env hcs t hF
  simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_neg).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t n = W3 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

private theorem quadratic_log_cut_thin (E : HeadInterpretation ℂ) (cs : List Condition)
    (hcs : ∀ env : String → ℂ,
      (∀ d ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env d) → env "n" ≠ 0 ∨ env "c" ∈ Complex.slitPlane) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests.body [quadraticLogArgument] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF d hd => ?_
  obtain rfl := List.mem_singleton.1 hd
  have hn : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "n") :=
    hF.mono fun _ h => h.2.2.2.1.2.2.2.resolve_left (by simp [Expr.closed])
  have harg : ∀ᶠ v in 𝓝 t, (env "c" * v ^ env "n") ≠ 0 := hF.mono fun _ h => h.2.2.2.2
  refine ⟨hn.mono fun _ h => ⟨trivial, trivial, trivial, Or.inr h⟩, ?_⟩
  have heval : ∀ v, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) quadraticLogArgument = env "c" * v ^ env "n" := by
    intro v
    simp [quadraticLogArgument, evalWithPowers, PowerExtension.complexWithHeads]
  by_cases hN : env "n" = 0
  · have hC := (hcs env hc).resolve_left (not_not_intro hN)
    exact Or.inr (Eventually.of_forall fun v => by simpa [heval, hN] using hC)
  · have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul harg.self_of_nhds
    exact Or.inl ((((HasNonzeroDerivativeNear.var t).pow hN hn).const_mul hc0).congr heval)

private theorem quadratic_log_chart_slit (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hc : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env quadraticLogChart) :
    env "n" ≠ 0 ∨ env "c" ∈ Complex.slitPlane := by
  simp [quadraticLogChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complexWithHeads, Expr.closed] at hc
  refine hc.imp_right fun h => ?_
  rcases h with ⟨k, hk, _⟩ | hs | ⟨_, k, hk⟩
  · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
  · exact hs
  · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact hk)).elim

theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests_holds_real :
    rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests.HoldsForAllExponents .real :=
  rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests_holds_of_laws InterpretationLaws.real LogDerivativeLaws.real

theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut_holds_off_all_cuts :
    rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.HoldsOffAllCutsWithHeads rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads])
    (fun E _ => quadratic_log_cut_thin E _ fun env hc =>
      quadratic_log_chart_slit E env (hc _ (List.mem_append_right _ List.mem_cons_self))) fun E _ env hc =>
      rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) env fun c h =>
        hc c (List.mem_append_left _ h)

open OSR.Calculus in
/-- `rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.withConstantsOffCut with id := "integration.rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut" }

/-- The heads of `rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut`. -/
noncomputable def rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads

theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads]) rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut_holds_off_all_cuts

theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests_holds_real :
    rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests.HoldsForAllExponents .real :=
  rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests_holds_of_laws _ _ PowerDerivativeLaws.real LogDerivativeLaws.real

theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut_holds_off_all_cuts :
    rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.HoldsOffAllCutsWithHeads rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads])
    (fun E _ => quadratic_log_cut_thin E _ fun env hc =>
      quadratic_log_chart_slit E env (hc _ (List.mem_append_right _ List.mem_cons_self))) fun E _ env hc =>
      rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (LogDerivativeLaws.complex_away_from_log_cut E) env fun c h =>
        hc c (List.mem_append_left _ h)

open OSR.Calculus in
/-- `rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.withConstantsOffCut with id := "integration.rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut" }

/-- The heads of `rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut`. -/
noncomputable def rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads

theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads]) rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut_holds_off_all_cuts

/-- A negative fractional order with constant logarithm and nonzero denominators. -/
def quadraticLogOrderSample {F : Type} [Field F] (k : String) : F :=
  if k = "q" then -(3 / 4) else if k = "n" ∨ k = "e" ∨ k = "b" then 0 else 1

/-- The sample is in the rule's domain at `x = 1`. -/
def QuadraticLogOrderInstance {F : Type} [Field F] (I : FieldInterpretation F) (P : PowerExtension I)
    (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P quadraticLogOrderSample c) ∧
    DefinedWithPowers I P (Function.update quadraticLogOrderSample "x" 1) (undefinedOnBranchCutsOf r.body r.offCutComplex)

local macro "quadratic_log_order_instance" : tactic =>
  `(tactic| norm_num [QuadraticLogOrderInstance, quadraticLogOrderSample, undefinedOnBranchCutsOf,
    quadraticLogArgument, quadraticLogChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.complex, PowerExtension.real, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Expr.closed,
    rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests,
    rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut,
    rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction,
    rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests,
    rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut,
    rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction])

theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests_instance :
    QuadraticLogOrderInstance FieldInterpretation.real PowerExtension.real rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests := by
  quadratic_log_order_instance

theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut_instance :
    QuadraticLogOrderInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut := by
  quadratic_log_order_instance

theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests_instance :
    QuadraticLogOrderInstance FieldInterpretation.real PowerExtension.real rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTests := by
  quadratic_log_order_instance

theorem rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut_instance :
    QuadraticLogOrderInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_03Rule013QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut := by
  quadratic_log_order_instance

end OSR.Rubi
