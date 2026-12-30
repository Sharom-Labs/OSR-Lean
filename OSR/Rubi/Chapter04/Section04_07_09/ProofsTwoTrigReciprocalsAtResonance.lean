module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.SignCalc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

private def piShift {𝕜 : Type} [Ring 𝕜] (π : 𝕜) (s : String) : 𝕜 :=
  if s = "a" then 0 else if s = "c" then π else 1

local macro "principal_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Function.update,
    evalWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    assignmentWithIntegralValues, Complex.mem_slitPlane_iff])

/-- Keep the release tests, which allow a nonzero phase difference of `π`. -/
def rubi04_07_09Rule096TwoSecsExpansionAsPrinted : CalculusRule := { rubi04_07_09Rule096TwoSecsExpansion with
  id := "integration.rubi04_07_09Rule096TwoSecsExpansionAsPrinted"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:94" }

/-- For unit slopes and a shift of `π`, the source exists but a written cosecant coefficient does not. -/
theorem rubi04_07_09Rule096TwoSecsExpansionAsPrinted_not_holds_real : ¬ rubi04_07_09Rule096TwoSecsExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_07_09Rule096TwoSecsExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_
    (piShift Real.pi) 0 ?_ ?_ ?_
  · intro i hi
    simp only [r, rubi04_07_09Rule096TwoSecsExpansionAsPrinted, rubi04_07_09Rule096TwoSecsExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi04_07_09Rule096TwoSecsExpansionAsPrinted, rubi04_07_09Rule096TwoSecsExpansion, piShift, FieldInterpretation.real, PowerExtension.real,
      Real.pi_ne_zero, Real.rpow_ofNat]
  · have h : ∀ᶠ y : ℝ in 𝓝 0, Real.cos y ≠ 0 :=
      Real.continuous_cos.continuousAt.eventually_ne (by simp)
    filter_upwards [h] with y hy
    have hπ : Real.cos (Real.pi + y) ≠ 0 := by rw [Real.cos_add, Real.sin_pi, Real.cos_pi]; simpa using hy
    real_defined [r, rubi04_07_09Rule096TwoSecsExpansionAsPrinted, rubi04_07_09Rule096TwoSecsExpansion, piShift, Function.update,
      FieldInterpretation.real, PowerExtension.real, hy, hπ]
  · intro Φ
    real_defined [r, rubi04_07_09Rule096TwoSecsExpansionAsPrinted, rubi04_07_09Rule096TwoSecsExpansion, piShift, FieldInterpretation.real, PowerExtension.real,
      Real.rpow_neg_one]

/-- For unit slopes and a shift of `π`, the source exists but a written cosecant coefficient does not. -/
theorem rubi04_07_09Rule096TwoSecsExpansionAsPrinted_not_holds_complex : ¬ rubi04_07_09Rule096TwoSecsExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi04_07_09Rule096TwoSecsExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_
    (piShift (Real.pi : ℂ)) 0 ?_ ?_ ?_
  · intro i hi
    simp only [r, rubi04_07_09Rule096TwoSecsExpansionAsPrinted, rubi04_07_09Rule096TwoSecsExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · principal_defined [r, rubi04_07_09Rule096TwoSecsExpansionAsPrinted, rubi04_07_09Rule096TwoSecsExpansion, piShift, FieldInterpretation.complex, PowerExtension.complex,
      Complex.ofReal_ne_zero, Real.pi_ne_zero, Complex.cpow_ofNat]
  · have h : ∀ᶠ y : ℂ in 𝓝 0, Complex.cos y ≠ 0 :=
      Complex.continuous_cos.continuousAt.eventually_ne (by simp)
    filter_upwards [h] with y hy
    have hπ : Complex.cos ((Real.pi : ℂ) + y) ≠ 0 := by rw [Complex.cos_add, Complex.sin_pi, Complex.cos_pi]; simpa using hy
    principal_defined [r, rubi04_07_09Rule096TwoSecsExpansionAsPrinted, rubi04_07_09Rule096TwoSecsExpansion, piShift, Function.update,
      FieldInterpretation.complex, PowerExtension.complex, hy, hπ]
  · intro Φ
    principal_defined [r, rubi04_07_09Rule096TwoSecsExpansionAsPrinted, rubi04_07_09Rule096TwoSecsExpansion, piShift, FieldInterpretation.complex, PowerExtension.complex,
      Complex.cpow_neg_one]

/-- At a zero sine of the phase difference, retain a single squared reciprocal. -/
def rubi04_07_09Rule096TwoSecsExpansionAtResonance : CalculusRule :=
  let δ : Expr := .app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
    (.app1 .neg (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "d") (.int (-1)))
  let q : Expr := .app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  let C : Expr := .app1 .cos δ
  { rubi04_07_09Rule096TwoSecsExpansion with
    id := "integration.rubi04_07_09Rule096TwoSecsExpansionAtResonance"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app1 .neg (.pow (.var "d") (.int 2)))) (.int 0),
      .ne (.var "d") (.int 0), .eq (.app1 .sin δ) (.int 0)]
    result := .app2 .mul C (.var "I1")
    integrals := [("I1", .app2 .mul q q)] }

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule096TwoSecsExpansionAtResonance_holds_of_laws (L : InterpretationLaws I P) (S : SignSymmetryLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule096TwoSecsExpansionAtResonance.conditions rubi04_07_09Rule096TwoSecsExpansionAtResonance.body rubi04_07_09Rule096TwoSecsExpansionAtResonance.result rubi04_07_09Rule096TwoSecsExpansionAtResonance.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_07_09Rule096TwoSecsExpansionAtResonance, rubi04_07_09Rule096TwoSecsExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, Function.update_of_ne, -mul_inv_rev] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hbd, hd, hsin⟩ := hc
  let δ := (b * c + -(a * d)) * d⁻¹
  change I.sin δ = 0 at hsin
  have hsign : (b - d) * (b + d) = 0 := by linear_combination hbd
  have hC : I.cos δ ^ 2 = 1 := by simpa [hsin] using L.fn.sq δ
  have hCi : (I.cos δ)⁻¹ = I.cos δ :=
    (eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using hC)).symm
  refine ⟨hF.1, hd, ?_⟩
  simp only [L.fn.sec_eq]
  change I.cos δ * ((I.cos (a + b * x))⁻¹ * (I.cos (a + b * x))⁻¹) = _
  rcases mul_eq_zero.1 hsign with hh | hh
  · have hb : b = d := by linear_combination hh
    have harg : c + d * x = δ + (a + b * x) := by dsimp [δ]; rw [hb]; field_simp; ring
    have hrel : I.cos (c + d * x) = I.cos δ * I.cos (a + b * x) := by
      rw [harg, L.fn.cos_add, hsin]; ring
    rw [hrel, hb]
    simp [mul_inv_rev, hCi, hd]; ring
  · have hb : b = -d := by linear_combination hh
    have harg : c + d * x = -(δ + (a + b * x)) := by dsimp [δ]; rw [hb]; field_simp; ring
    have hrel : I.cos (c + d * x) = (I.cos δ * I.cos (a + b * x)) := by
      rw [harg, S.cos_neg, L.fn.cos_add, hsin]; ring
    rw [hrel, hb]
    simp [mul_inv_rev, hCi, hd]; ring

end

theorem rubi04_07_09Rule096TwoSecsExpansionAtResonance_holds_real : rubi04_07_09Rule096TwoSecsExpansionAtResonance.HoldsForAllExponents .real :=
  rubi04_07_09Rule096TwoSecsExpansionAtResonance_holds_of_laws InterpretationLaws.real (SignSymmetryLaws.real .none)

theorem rubi04_07_09Rule096TwoSecsExpansionAtResonance_holds_complex : rubi04_07_09Rule096TwoSecsExpansionAtResonance.HoldsForAllExponents .complex := .of_off_all_cuts (by decide)
  (rubi04_07_09Rule096TwoSecsExpansionAtResonance_holds_of_laws InterpretationLaws.complex (SignSymmetryLaws.complex .none))

/-- Keep the release tests, which allow a nonzero phase difference of `π`. -/
def rubi04_07_09Rule097TwoCscsExpansionAsPrinted : CalculusRule := { rubi04_07_09Rule097TwoCscsExpansion with
  id := "integration.rubi04_07_09Rule097TwoCscsExpansionAsPrinted"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.9 Active trig functions:95" }

/-- For unit slopes and a shift of `π`, the source exists but a written cosecant coefficient does not. -/
theorem rubi04_07_09Rule097TwoCscsExpansionAsPrinted_not_holds_real : ¬ rubi04_07_09Rule097TwoCscsExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi04_07_09Rule097TwoCscsExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_
    (piShift Real.pi) (Real.pi / 2) ?_ ?_ ?_
  · intro i hi
    simp only [r, rubi04_07_09Rule097TwoCscsExpansionAsPrinted, rubi04_07_09Rule097TwoCscsExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi04_07_09Rule097TwoCscsExpansionAsPrinted, rubi04_07_09Rule097TwoCscsExpansion, piShift, FieldInterpretation.real, PowerExtension.real,
      Real.pi_ne_zero, Real.rpow_ofNat]
  · have h : ∀ᶠ y : ℝ in 𝓝 (Real.pi / 2), Real.sin y ≠ 0 :=
      Real.continuous_sin.continuousAt.eventually_ne (by simp)
    filter_upwards [h] with y hy
    have hπ : Real.sin (Real.pi + y) ≠ 0 := by rw [Real.sin_add, Real.sin_pi, Real.cos_pi]; simpa using hy
    real_defined [r, rubi04_07_09Rule097TwoCscsExpansionAsPrinted, rubi04_07_09Rule097TwoCscsExpansion, piShift, Function.update,
      FieldInterpretation.real, PowerExtension.real, hy, hπ]
  · intro Φ
    real_defined [r, rubi04_07_09Rule097TwoCscsExpansionAsPrinted, rubi04_07_09Rule097TwoCscsExpansion, piShift, FieldInterpretation.real, PowerExtension.real,
      Real.rpow_neg_one]

/-- For unit slopes and a shift of `π`, the source exists but a written cosecant coefficient does not. -/
theorem rubi04_07_09Rule097TwoCscsExpansionAsPrinted_not_holds_complex : ¬ rubi04_07_09Rule097TwoCscsExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi04_07_09Rule097TwoCscsExpansionAsPrinted
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_
    (piShift (Real.pi : ℂ)) ((Real.pi : ℂ) / 2) ?_ ?_ ?_
  · intro i hi
    simp only [r, rubi04_07_09Rule097TwoCscsExpansionAsPrinted, rubi04_07_09Rule097TwoCscsExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · principal_defined [r, rubi04_07_09Rule097TwoCscsExpansionAsPrinted, rubi04_07_09Rule097TwoCscsExpansion, piShift, FieldInterpretation.complex, PowerExtension.complex,
      Complex.ofReal_ne_zero, Real.pi_ne_zero, Complex.cpow_ofNat]
  · have h : ∀ᶠ y : ℂ in 𝓝 ((Real.pi : ℂ) / 2), Complex.sin y ≠ 0 :=
      Complex.continuous_sin.continuousAt.eventually_ne (by simp)
    filter_upwards [h] with y hy
    have hπ : Complex.sin ((Real.pi : ℂ) + y) ≠ 0 := by rw [Complex.sin_add, Complex.sin_pi, Complex.cos_pi]; simpa using hy
    principal_defined [r, rubi04_07_09Rule097TwoCscsExpansionAsPrinted, rubi04_07_09Rule097TwoCscsExpansion, piShift, Function.update,
      FieldInterpretation.complex, PowerExtension.complex, hy, hπ]
  · intro Φ
    principal_defined [r, rubi04_07_09Rule097TwoCscsExpansionAsPrinted, rubi04_07_09Rule097TwoCscsExpansion, piShift, FieldInterpretation.complex, PowerExtension.complex,
      Complex.cpow_neg_one]

/-- At a zero sine of the phase difference, retain a single squared reciprocal. -/
def rubi04_07_09Rule097TwoCscsExpansionAtResonance : CalculusRule :=
  let δ : Expr := .app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c"))
    (.app1 .neg (.app2 .mul (.var "a") (.var "d")))) (.pow (.var "d") (.int (-1)))
  let q : Expr := .app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))
  let C : Expr := .app1 .cos δ
  let C : Expr := .app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) C
  { rubi04_07_09Rule097TwoCscsExpansion with
    id := "integration.rubi04_07_09Rule097TwoCscsExpansionAtResonance"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app1 .neg (.pow (.var "d") (.int 2)))) (.int 0),
      .ne (.var "d") (.int 0), .eq (.app1 .sin δ) (.int 0)]
    result := .app2 .mul C (.var "I1")
    integrals := [("I1", .app2 .mul q q)] }

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule097TwoCscsExpansionAtResonance_holds_of_laws (L : InterpretationLaws I P) (S : SignSymmetryLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule097TwoCscsExpansionAtResonance.conditions rubi04_07_09Rule097TwoCscsExpansionAtResonance.body rubi04_07_09Rule097TwoCscsExpansionAtResonance.result rubi04_07_09Rule097TwoCscsExpansionAtResonance.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_07_09Rule097TwoCscsExpansionAtResonance, rubi04_07_09Rule097TwoCscsExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Expr.closed, Function.update_of_ne, -mul_inv_rev] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hbd, hd, hsin⟩ := hc
  let δ := (b * c + -(a * d)) * d⁻¹
  change I.sin δ = 0 at hsin
  have hsign : (b - d) * (b + d) = 0 := by linear_combination hbd
  have hC : I.cos δ ^ 2 = 1 := by simpa [hsin] using L.fn.sq δ
  have hCi : (I.cos δ)⁻¹ = I.cos δ :=
    (eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using hC)).symm
  refine ⟨hF.1, hd, ?_⟩
  simp only [L.fn.csc_eq]
  change b * d⁻¹ * I.cos δ * ((I.sin (a + b * x))⁻¹ * (I.sin (a + b * x))⁻¹) = _
  rcases mul_eq_zero.1 hsign with hh | hh
  · have hb : b = d := by linear_combination hh
    have harg : c + d * x = δ + (a + b * x) := by dsimp [δ]; rw [hb]; field_simp; ring
    have hrel : I.sin (c + d * x) = I.cos δ * I.sin (a + b * x) := by
      rw [harg, L.fn.sin_add, hsin]; ring
    rw [hrel, hb]
    simp [mul_inv_rev, hCi, hd]; ring
  · have hb : b = -d := by linear_combination hh
    have harg : c + d * x = -(δ + (a + b * x)) := by dsimp [δ]; rw [hb]; field_simp; ring
    have hrel : I.sin (c + d * x) = -(I.cos δ * I.sin (a + b * x)) := by
      rw [harg, S.sin_neg, L.fn.sin_add, hsin]; ring
    rw [hrel, hb]
    simp [mul_inv_rev, hCi, hd]; ring

end

theorem rubi04_07_09Rule097TwoCscsExpansionAtResonance_holds_real : rubi04_07_09Rule097TwoCscsExpansionAtResonance.HoldsForAllExponents .real :=
  rubi04_07_09Rule097TwoCscsExpansionAtResonance_holds_of_laws InterpretationLaws.real (SignSymmetryLaws.real .none)

theorem rubi04_07_09Rule097TwoCscsExpansionAtResonance_holds_complex : rubi04_07_09Rule097TwoCscsExpansionAtResonance.HoldsForAllExponents .complex := .of_off_all_cuts (by decide)
  (rubi04_07_09Rule097TwoCscsExpansionAtResonance_holds_of_laws InterpretationLaws.complex (SignSymmetryLaws.complex .none))

end OSR.Rubi
