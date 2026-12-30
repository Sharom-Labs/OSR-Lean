module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules001To002OfTwoQuadraticBinomialPowers -- shake: keep (integer-exponent refutations in the layout)
import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules003To005OfXPowerAndTwoQuadraticBinomialPowers -- shake: keep (integer-exponent refutations in the layout)
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-!
# Opposite quadratic binomials at order minus one

The written primitives divide by `p + 1`. Instead, for `A = a + b x²`
and `B = c + d x²`, the written cancellation gives `c A + a B = 2 a c`.
Raise each binomial order in turn. This uses only the original nonzero
intercepts, and at `p = -1` splits the product into single binomial poles.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def resonanceEnv {𝕜 : Type} [Ring 𝕜] (s : String) : 𝕜 :=
  if s = "a" ∨ s = "c" then 2 else if s = "d" ∨ s = "p" ∨ s = "m" then -1 else 1

private theorem real_resonance_bases :
    ∀ᶠ v : ℝ in 𝓝 1, 0 < v ∧ 0 < 2 + v ^ 2 ∧ 0 < 2 - v ^ 2 := by
  have hA : Continuous (fun v : ℝ => 2 + v ^ 2) := by fun_prop
  have hB : Continuous (fun v : ℝ => 2 - v ^ 2) := by fun_prop
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num),
    hA.continuousAt.tendsto.eventually (eventually_gt_nhds (show (0 : ℝ) < 2 + 1 ^ 2 by norm_num)),
    hB.continuousAt.tendsto.eventually (eventually_gt_nhds (show (0 : ℝ) < 2 - 1 ^ 2 by norm_num))] with v hv hAv hBv
  exact ⟨hv, hAv, hBv⟩

private theorem complex_resonance_bases :
    ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane ∧ 2 + v ^ 2 ∈ Complex.slitPlane ∧
      2 - v ^ 2 ∈ Complex.slitPlane := by
  have hA : Continuous (fun v : ℂ => 2 + v ^ 2) := by fun_prop
  have hB : Continuous (fun v : ℂ => 2 - v ^ 2) := by fun_prop
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show (1 : ℂ) ∈ Complex.slitPlane by simp),
    hA.continuousAt.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds (show (2 : ℂ) + 1 ^ 2 ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff])),
    hB.continuousAt.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds (show (2 : ℂ) - 1 ^ 2 ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff]))] with v hv hAv hBv
  exact ⟨hv, hAv, hBv⟩

/-- At `x = 1`, take `a = c = 2`, `b = 1` and `d = p = -1`.
The source is regular, but the written divisor vanishes. -/
theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm_not_holds_real :
    ¬ rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm.HoldsForAllExponents .real := by
  intro h
  have hg : ∀ g ∈ rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real resonanceEnv g := by
    real_defined [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm, resonanceEnv]
  have hf : ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update resonanceEnv "x" v) rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm.body := by
    filter_upwards [real_resonance_bases] with v ⟨hv, ha, hc⟩
    real_defined [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm, resonanceEnv, Function.update, ← sub_eq_add_neg, hv, ha, hc, hv.ne', ha.ne', hc.ne']
  have hz := (h resonanceEnv hg 1 hf).1.self_of_nhds
  real_defined [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm, resonanceEnv, Function.update] at hz

/-- The same regular witness refutes the principal-value formula. -/
theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm_not_holds_complex :
    ¬ rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm.HoldsForAllExponents .complex := by
  refine not_holdsForAllExponents_of_result_not_defined (r := rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm) rfl rfl resonanceEnv ?_ 1 ?_ ?_ ?_
  · constants_off_cuts [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm, resonanceEnv]
  · complex_defined [ConditionHoldsWithPowers, DefinedWithPowers, rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm, resonanceEnv, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_resonance_bases] with v ⟨hv, ha, hc⟩
    complex_defined [ConditionHoldsWithPowers, DefinedWithPowers, rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm, resonanceEnv, Function.update, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ← sub_eq_add_neg,
      hv, ha, hc, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero ha, Complex.slitPlane_ne_zero hc]
  · complex_defined [ConditionHoldsWithPowers, DefinedWithPowers, rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm, resonanceEnv, Function.update, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- At `x = 1`, take `a = c = 2`, `b = e = 1` and `d = m = p = -1`.
The source is regular, but the written divisor vanishes. -/
theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm_not_holds_real :
    ¬ rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm.HoldsForAllExponents .real := by
  intro h
  have hg : ∀ g ∈ rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real resonanceEnv g := by
    real_defined [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm, resonanceEnv]
  have hf : ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update resonanceEnv "x" v) rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm.body := by
    filter_upwards [real_resonance_bases] with v ⟨hv, ha, hc⟩
    real_defined [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm, resonanceEnv, Function.update, ← sub_eq_add_neg, hv, ha, hc, hv.ne', ha.ne', hc.ne']
  have hz := (h resonanceEnv hg 1 hf).1.self_of_nhds
  real_defined [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm, resonanceEnv, Function.update] at hz

/-- The same regular witness refutes the principal-value formula. -/
theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm_not_holds_complex :
    ¬ rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm.HoldsForAllExponents .complex := by
  refine not_holdsForAllExponents_of_result_not_defined (r := rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm) rfl rfl resonanceEnv ?_ 1 ?_ ?_ ?_
  · constants_off_cuts [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm, resonanceEnv]
  · complex_defined [ConditionHoldsWithPowers, DefinedWithPowers, rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm, resonanceEnv, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_resonance_bases] with v ⟨hv, ha, hc⟩
    complex_defined [ConditionHoldsWithPowers, DefinedWithPowers, rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm, resonanceEnv, Function.update, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, ← sub_eq_add_neg,
      hv, ha, hc, Complex.slitPlane_ne_zero hv, Complex.slitPlane_ne_zero ha, Complex.slitPlane_ne_zero hc]
  · complex_defined [ConditionHoldsWithPowers, DefinedWithPowers, rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm, resonanceEnv, Function.update, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

namespace OppositeQuadraticSplitting

def squaredX : Expr := .pow (.var "x") (.int 2)
def binomialA : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") squaredX)
def binomialB : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") squaredX)
def product (W U V : Expr) : Expr := .app2 .mul (.app2 .mul W U) V
def orderP : Expr := .var "p"
def nextP : Expr := .app2 .add orderP (.int 1)
def halfInv (a : String) : Expr := .app2 .div (.int 1) (.app2 .mul (.int 2) (.var a))
def splitAtIntercepts (r : CalculusRule) (W : Expr) : CalculusRule :=
  { r with
    id := r.id ++ "ByOppositeBinomialSplitting"
    shape := .antiderivRec
    result := .app2 .add (.app2 .mul (halfInv "a") (.var "I1")) (.app2 .mul (halfInv "c") (.var "I2"))
    integrals := [("I1", product W (.pow binomialA nextP) (.pow binomialB orderP)),
      ("I2", product W (.pow binomialA orderP) (.pow binomialB nextP))] }

end OppositeQuadraticSplitting

open OppositeQuadraticSplitting

private def crossTermZero : Condition :=
  .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)
private def interceptNonzero (s : String) : Condition := .ne (.var s) (.int 0)

private theorem split_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (r : CalculusRule) (W : Expr) (hF : r.body = product W (.pow binomialA orderP) (.pow binomialB orderP))
    (hcross : crossTermZero ∈ r.conditions) (ha : interceptNonzero "a" ∈ r.conditions)
    (hc : interceptNonzero "c" ∈ r.conditions) :
    let s := splitAtIntercepts r W
    ReductionHoldsForAllExponents I P "x" s.conditions s.body s.result s.integrals := by
  simp only [splitAtIntercepts, hF]
  apply reductionHoldsForAllExponents_of_linear (by rfl)
  intro env hcs v h
  let ρ := Function.update env "x" v
  let q := env "p"
  let A := evalWithPowers I P ρ binomialA
  let B := evalWithPowers I P ρ binomialB
  have hr : env "b" * env "c" + env "a" * env "d" = 0 := by
    simpa [crossTermZero, ConditionHoldsWithPowers, evalWithPowers] using (hcs _ hcross).2.2
  have ha0 : env "a" ≠ 0 := by
    simpa [interceptNonzero, ConditionHoldsWithPowers, evalWithPowers] using (hcs _ ha).2.2
  have hc0 : env "c" ≠ 0 := by
    simpa [interceptNonzero, ConditionHoldsWithPowers, evalWithPowers] using (hcs _ hc).2.2
  have he : env "c" * A + env "a" * B = 2 * env "a" * env "c" := by
    simp [A, B, binomialA, binomialB, squaredX, evalWithPowers, ρ]
    linear_combination (P.pow v 2) * hr
  have hA : P.powDefined A q := h.1.2.2.2.resolve_left (fun hh => by simp [orderP] at hh)
  have hB : P.powDefined B q := h.2.2.2.resolve_left (fun hh => by simp [orderP] at hh)
  have hA' : DefinedWithPowers I P ρ (.pow binomialA nextP) :=
    ⟨h.1.2.1, ⟨h.1.2.2.1, trivial⟩, .inr (by
      simpa [nextP, orderP, evalWithPowers, ρ, q] using K.defined_add_one hA)⟩
  have hB' : DefinedWithPowers I P ρ (.pow binomialB nextP) :=
    ⟨h.2.1, ⟨h.2.2.1, trivial⟩, .inr (by
      simpa [nextP, orderP, evalWithPowers, ρ, q] using K.defined_add_one hB)⟩
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨⟨h.1.1, hA'⟩, h.2⟩
    · exact ⟨h.1, hB'⟩
  · intro w hw
    have w1 := hw _ (List.mem_cons_self ..)
    have w2 := hw _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine ⟨by simp [halfInv, DefinedWithPowers, evalWithPowers, assignmentWithConstantIntegralValues, ha0, hc0], ?_⟩
    simp [halfInv, evalWithPowers, assignmentWithConstantIntegralValues, w1, w2]
    simp only [product, nextP, orderP, evalWithPowers, Int.cast_one]

    change ((env "a")⁻¹ * (2 : 𝕜)⁻¹) * (evalWithPowers I P ρ W * P.pow A (q + 1) * P.pow B q) +
      ((env "c")⁻¹ * (2 : 𝕜)⁻¹) * (evalWithPowers I P ρ W * P.pow A q * P.pow B (q + 1)) =
      evalWithPowers I P ρ W * P.pow A q * P.pow B q
    rw [K.pow_add_one q (K.ne_zero _ _ hA), K.pow_add_one q (K.ne_zero _ _ hB)]
    generalize evalWithPowers I P ρ W = z, P.pow A q = u, P.pow B q = w'
    calc
      _ = z * u * w' * (env "c" * A + env "a" * B) / (2 * env "a" * env "c") := by
        field_simp [ha0, hc0]
      _ = _ := by rw [he]; field_simp [ha0, hc0]

/-- Split opposite quadratic binomials without dividing by the shifted order. -/
def rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormByOppositeBinomialSplitting : CalculusRule := splitAtIntercepts
  rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm (.pow (.var "x") (.int 3))

theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormByOppositeBinomialSplitting_holds_real :
    rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormByOppositeBinomialSplitting.HoldsForAllExponents .real :=
  split_reduction PowerDerivativeLaws.real rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm _ rfl
    (by simp [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm, crossTermZero])
    (by simp [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm, interceptNonzero])
    (by simp [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm, interceptNonzero])

theorem rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormByOppositeBinomialSplitting_holds_complex :
    rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedFormByOppositeBinomialSplitting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  split_reduction PowerDerivativeLaws.complex rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm _ rfl
    (by simp [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm, crossTermZero])
    (by simp [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm, interceptNonzero])
    (by simp [rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm, interceptNonzero])

/-- Split opposite quadratic binomials without dividing by the shifted order. -/
def rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormByOppositeBinomialSplitting : CalculusRule := splitAtIntercepts
  rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))

theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormByOppositeBinomialSplitting_holds_real :
    rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormByOppositeBinomialSplitting.HoldsForAllExponents .real :=
  split_reduction PowerDerivativeLaws.real rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm _ rfl
    (by simp [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm, crossTermZero])
    (by simp [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm, interceptNonzero])
    (by simp [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm, interceptNonzero])

theorem rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormByOppositeBinomialSplitting_holds_complex :
    rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedFormByOppositeBinomialSplitting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  split_reduction PowerDerivativeLaws.complex rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm _ rfl
    (by simp [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm, crossTermZero])
    (by simp [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm, interceptNonzero])
    (by simp [rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm, interceptNonzero])

end OSR.Rubi
