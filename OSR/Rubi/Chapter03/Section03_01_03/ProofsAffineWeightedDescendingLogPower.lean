module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
import Mathlib.Data.String.Basic
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LogarithmParts
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Descend the logarithm power against an affine weight

The coefficient in the reduction comes from the primitive of the weight.
The remaining term is the derivative of the logarithm power; the order
of that power and the order of the weight are not selection conditions here.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A constant logarithm is in the off-cut chart precisely when its argument is in the slit plane. -/
def affineLogReductionChart : Condition := .or (.ne (.var "n") (.int 0))
  (.defined (.pow (.var "c") (.app2 .div (.int 1) (.int 2))))

abbrev affineLogReductionArgument : Expr := .app2 .mul (.var "c") (.pow (.var "x") (.var "n"))

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests : CalculusRule :=
  { rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction with
    id := "integration.rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests"
    conditions := [.ne (.var "d") (.int 0)]
    offCutComplex := []
    description := "Descend the logarithm power whenever the primitive of the weight has a nonzero denominator" }

def rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut : CalculusRule :=
  { rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests with
    id := "integration.rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut"
    conditions := rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests.conditions ++ [affineLogReductionChart]
    offCutComplex := [affineLogReductionArgument] }

def rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut.heads : List HeadSemantics := []

def rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests : CalculusRule :=
  { rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests"
    conditions := [.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)]
    offCutComplex := []
    description := "Descend the logarithm power whenever the primitive of the weight has a nonzero denominator" }

def rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut : CalculusRule :=
  { rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests with
    id := "integration.rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut"
    conditions := rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.conditions ++ [affineLogReductionChart]
    offCutComplex := [affineLogReductionArgument] }

def rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads : List HeadSemantics := []

private theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests_holds_of_laws {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests.conditions
        rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests.body rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests.result
        rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests) rfl (by decide) fun
      env hc x hF => ?_
  simp only [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "d" = d,
      env "e" = e at *
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hp2 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := p + -1) (r := P.pow (a + b * I.ln
      (c * P.pow x n)) p * (a + b * I.ln (c * P.pow x n))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := p + -1 * 1) (r := P.pow
      (a + b * I.ln (c * P.pow x n)) p * (a + b * I.ln (c * P.pow x n))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  have hn1 : d + e * x ≠ 0 := fun h => H9 (by linear_combination (d + e * x) * h)
  have hn2 : d + e * x ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨H6, H7⟩, hp3.1⟩, hn2⟩, ⟨⟨⟨⟨⟨H6, H7⟩, H8⟩, mul_ne_zero hc hn2⟩, hc⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H7 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H7)

  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize I.ln (c * X1) = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

private theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_of_laws {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.conditions rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.body rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.result rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "p" = p at *
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := q + 1) (r := P.pow (d + e * x) q * (d + e
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := q + 1 + -1) (r := P.pow (d + e * x) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := p + -1) (r := P.pow (a + b
      * I.ln (c * P.pow x n)) p * (a + b * I.ln (c * P.pow x n))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.ln (c * P.pow x n)) (e := p + -1 * 1) (r := P.pow (a + b
      * I.ln (c * P.pow x n)) p * (a + b * I.ln (c * P.pow x n))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2]
  have hn1 : q + 1 ≠ 0 := right_ne_zero_of_mul hc
  have hn2 : e * (q + 1) ≠ 0 := hc
  refine ⟨⟨⟨hp1.1, ⟨H9, H10⟩, hp5.1⟩, (L.pow.ne_zero _ _ H9)⟩, ⟨⟨⟨⟨hp1.1, ⟨H9, H10⟩, H11⟩, hn2⟩,
      hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H10)
  have he0 := left_ne_zero_of_mul hc

  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) q = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize P.pow (a + b * X3) p = X4 at *
  generalize eD1 : a + b * X3 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

private theorem affine_log_reduction_cut_thin (E : HeadInterpretation ℂ) (cs : List Condition)
    (body : Expr)
    (hpow : ∀ (env : String → ℂ) (v : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) body →
        (PowerExtension.complexWithHeads E).powDefined v (env "n") ∧ (env "c" * v ^ env "n") ≠ 0)
    (hcs : ∀ env : String → ℂ,
      (∀ d ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env d) → env "n" ≠ 0 ∨ env "c" ∈ Complex.slitPlane) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs body [affineLogReductionArgument] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF d hd => ?_
  obtain rfl := List.mem_singleton.1 hd
  have hn := hF.mono fun v h => (hpow env v h).1
  have harg := hF.mono fun v h => (hpow env v h).2
  refine ⟨hn.mono fun _ h => ⟨trivial, trivial, trivial, Or.inr h⟩, ?_⟩
  have heval : ∀ v, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) affineLogReductionArgument = env "c" * v ^ env "n" := by
    intro v
    simp [affineLogReductionArgument, evalWithPowers, PowerExtension.complexWithHeads]
  by_cases hN : env "n" = 0
  · have hC := (hcs env hc).resolve_left (not_not_intro hN)
    exact Or.inr (Eventually.of_forall fun v => by simpa [heval, hN] using hC)
  · have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul harg.self_of_nhds
    exact Or.inl ((((HasNonzeroDerivativeNear.var t).pow hN hn).const_mul hc0).congr heval)

private theorem affine_log_reduction_chart_slit (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hc : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env affineLogReductionChart) :
    env "n" ≠ 0 ∨ env "c" ∈ Complex.slitPlane := by
  simp [affineLogReductionChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complexWithHeads, Expr.closed] at hc
  refine hc.imp_right fun h => ?_
  rcases h with ⟨k, hk, _⟩ | hs | ⟨_, k, hk⟩
  · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
  · exact hs
  · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact hk)).elim

theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests_holds_real :
    rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests.HoldsForAllExponents .real :=
  rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests_holds_of_laws InterpretationLaws.real LogDerivativeLaws.real

theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut_holds_off_all_cuts :
    rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut.HoldsOffAllCutsWithHeads rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut.heads])
  · intro E _
    refine affine_log_reduction_cut_thin E _ _ (fun env x h => ?_) fun env hc =>
      affine_log_reduction_chart_slit E env (hc _ (List.mem_append_right _ List.mem_cons_self))
    exact ⟨h.1.1.2.2.1.2.2.2.resolve_left (by simp [Expr.closed]), h.1.1.2.2.2⟩
  · intro E _ env hc
    exact rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env fun c h => hc c (List.mem_append_left _ h)

open OSR.Calculus in
/-- `rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCutWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut.withConstantsOffCut with id := "integration.rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCutWithConstantsOffCut" }

/-- The heads of `rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCutWithConstantsOffCut`. -/
noncomputable def rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCutWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut.heads

theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCutWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCutWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCutWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut.heads]) rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut_holds_off_all_cuts

theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_real :
    rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.HoldsForAllExponents .real :=
  rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_of_laws InterpretationLaws.real LogDerivativeLaws.real

theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut_holds_off_all_cuts :
    rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.HoldsOffAllCutsWithHeads rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads])
  · intro E _
    refine affine_log_reduction_cut_thin E _ _ (fun env x h => ?_) fun env hc =>
      affine_log_reduction_chart_slit E env (hc _ (List.mem_append_right _ List.mem_cons_self))
    exact ⟨h.2.1.2.2.1.2.2.2.resolve_left (by simp [Expr.closed]), h.2.1.2.2.2⟩
  · intro E _ env hc
    exact rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E)
      (LogDerivativeLaws.complex_away_from_log_cut E) env fun c h => hc c (List.mem_append_left _ h)

open OSR.Calculus in
/-- `rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.withConstantsOffCut with id := "integration.rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut" }

/-- The heads of `rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut`. -/
noncomputable def rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads

theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCutWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut.heads]) rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut_holds_off_all_cuts

/-- `n=q=0` and `p=1/3` give a defined input outside the old order tests. -/
def affineLogReductionSample {F : Type} [Field F] (k : String) : F :=
  if k = "p" then 1 / 3 else if k = "q" ∨ k = "n" then 0 else 1

/-- The sample has a defined input at `x=1` in the rule's domain. -/
def AffineLogReductionInstance {F : Type} [Field F] (I : FieldInterpretation F) (P : PowerExtension I)
    (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P affineLogReductionSample c) ∧
    DefinedWithPowers I P (Function.update affineLogReductionSample "x" 1) (undefinedOnBranchCutsOf r.body r.offCutComplex)

local macro "affine_log_reduction_instance" : tactic =>
  `(tactic| norm_num [AffineLogReductionInstance, affineLogReductionSample, undefinedOnBranchCutsOf,
    affineLogReductionArgument, affineLogReductionChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.complex, PowerExtension.real, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Expr.closed,
    rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction,
    rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests,
    rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut,
    rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction,
    rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests,
    rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut])

theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests_instance :
    AffineLogReductionInstance FieldInterpretation.real PowerExtension.real rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests := by
  affine_log_reduction_instance

theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut_instance :
    AffineLogReductionInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTestsOffLogCut := by
  affine_log_reduction_instance

theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_instance :
    AffineLogReductionInstance FieldInterpretation.real PowerExtension.real rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests := by
  affine_log_reduction_instance

theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut_instance :
    AffineLogReductionInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsOffLogCut := by
  affine_log_reduction_instance

def affineLogPowerConstantCondition : Condition :=
  .eq (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)

def affineFactor : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))

def affineLogPowerExpr : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln affineLogReductionArgument))) (.var "p")

def rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionConstantLogPower : CalculusRule :=
  { rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests with
    id := "integration.rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionConstantLogPower"
    shape := .antideriv
    conditions := rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests.conditions ++ [affineLogPowerConstantCondition]
    result := .app2 .mul (.app2 .mul (.var "x") affineLogPowerExpr)
      (.pow (.app2 .mul (.var "d") affineFactor) (.int (-1)))
    integrals := []
    description := "Integrate the weight times a constant logarithm power, including on the complex logarithm cut" }

def rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower : CalculusRule :=
  { rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests with
    id := "integration.rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower"
    shape := .antideriv
    conditions := rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.conditions ++ [affineLogPowerConstantCondition]
    result := .app2 .mul (.app2 .mul (.pow affineFactor (.app2 .add (.var "q") (.int 1))) affineLogPowerExpr)
      (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))
    integrals := []
    description := "Integrate the weight times a constant logarithm power, including on the complex logarithm cut" }

private theorem affine_log_power_eq_of_constant (env : String → ℂ) (t v : ℂ)
    (h : (env "b" = 0 ∨ env "n" = 0) ∨ env "p" = 0) :
    PowerExtension.complex.pow
      (env "a" + env "b" * FieldInterpretation.complex.ln (env "c" * PowerExtension.complex.pow v (env "n"))) (env "p") =
      PowerExtension.complex.pow
      (env "a" + env "b" * FieldInterpretation.complex.ln (env "c" * PowerExtension.complex.pow t (env "n"))) (env "p") := by
  rcases h with (hb | hn) | hp <;> simp [*, PowerExtension.complex]

theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionConstantLogPower_holds_complex :
    rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionConstantLogPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  simp [rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionConstantLogPower, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction,
    affineFactor, affineLogPowerExpr, affineLogReductionArgument, affineLogPowerConstantCondition,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc hF ⊢
  have K := PowerDerivativeLaws.complex
  simp only [K.pow_two] at hF ⊢
  obtain ⟨⟨⟨hx, hl⟩, hp⟩, hD⟩ := hF
  have hd : env "d" ≠ 0 := hc.1
  have hDn := hD.mono fun v hv => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one hv)
  have hD0 : env "d" + env "e" * t ≠ 0 := hDn.self_of_nhds
  refine ⟨⟨⟨⟨hx, hl⟩, hp⟩, ?_⟩, ?_⟩
  · exact hDn.mono fun _ hv => Or.inl ⟨hd, hv⟩
  have hD' := (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")).const_mul (env "d")
  have h := ((hasDerivAt_id' t).fun_mul (hD'.inv (mul_ne_zero hd hD0))).mul_const
    (PowerExtension.complex.pow
      (env "a" + env "b" * FieldInterpretation.complex.ln (env "c" * PowerExtension.complex.pow t (env "n"))) (env "p"))
  refine hasDerivAt_congr_of_forall_eq h (fun v => by rw [K.pow_neg_one, affine_log_power_eq_of_constant env t v hc.2]; simp only [Pi.inv_apply]; ring) ?_
  simp only [Pi.inv_apply, K.pow_neg_one]
  field_simp
  ring

theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower_holds_complex :
    rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  simp [rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction,
    affineFactor, affineLogPowerExpr, affineLogReductionArgument, affineLogPowerConstantCondition,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc hF ⊢
  have K := PowerDerivativeLaws.complex
  obtain ⟨hD, ⟨hx, hl⟩, hp⟩ := hF
  have hD' := hD.mono fun _ h => K.defined_of_eq_add_int (1) (q := env "q" + 1) h (by simp)
  have hd := K.ne_zero _ _ hD.self_of_nhds
  refine ⟨⟨⟨hD', ⟨hx, hl⟩, hp⟩, Or.inl hc.1⟩, ?_⟩
  have h := K.hasDerivAt_affine_pow_div hD'.self_of_nhds
  rw [K.pow_add_one _ hd] at h
  have hh := (h.mul_const (PowerExtension.complex.pow
      (env "a" + env "b" * FieldInterpretation.complex.ln (env "c" * PowerExtension.complex.pow t (env "n"))) (env "p"))).mul_const
    (env "e" * (env "q" + 1))⁻¹
  refine hasDerivAt_congr_of_forall_eq hh (fun v => by rw [K.pow_neg_one, affine_log_power_eq_of_constant env t v hc.2]) ?_
  field_simp [hc.1.1, hc.1.2]

/-- `c=-1` puts the logarithm on the cut, but the logarithm power is constant. -/
def affineLogReductionCutSample (k : String) : ℂ :=
  if k = "c" then -1 else if k = "b" then 0 else affineLogReductionSample k

/-- The constant factor and the weight are defined on the cut at `x=1`. -/
def AffineLogReductionCutInstance (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex affineLogReductionCutSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update affineLogReductionCutSample "x" 1) r.body

theorem rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionConstantLogPower_instance :
    AffineLogReductionCutInstance rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionConstantLogPower := by
  norm_num [AffineLogReductionCutInstance, affineLogReductionCutSample, affineLogReductionSample,
    rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionConstantLogPower, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionWithoutOrderTests, rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReduction,
    affineLogPowerConstantCondition, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed]

theorem rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower_instance :
    AffineLogReductionCutInstance rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower := by
  norm_num [AffineLogReductionCutInstance, affineLogReductionCutSample, affineLogReductionSample,
    rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests, rubi03_01_03Rule009LinearPowerTimesPowerOfLinearInLogOfXPowerReduction,
    affineLogPowerConstantCondition, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed]

end OSR.Rubi
