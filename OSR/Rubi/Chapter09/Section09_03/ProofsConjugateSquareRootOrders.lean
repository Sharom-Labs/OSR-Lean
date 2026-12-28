module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.ProofsRules009To011OfPowerOfSqrtBinomialByRewriting
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.SubstitutionRule

@[expose] public noncomputable section

/-! # Conjugate square-root factors at every integer order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {K : Type} [NontriviallyNormedField K]
  {I : FieldInterpretation K} {P : PowerExtension I}

private theorem conjugate_power (L : InterpretationLaws I P) {S T C X : K} (k : ℤ)
    (h : S*T = C*X) (hc : C ≠ 0) (hx : X ≠ 0) :
    P.powDefined T (-(k : K)) ∧ P.powDefined C k ∧
      P.pow C k * (X^k * P.pow T (-(k : K))) = P.pow S k := by
  have hs : S ≠ 0 := left_ne_zero_of_mul (h ▸ mul_ne_zero hc hx)
  have ht : T ≠ 0 := right_ne_zero_of_mul (h ▸ mul_ne_zero hc hx)
  have he : -(k : K) = ↑(-k) := by push_cast; ring
  rw [he]
  refine ⟨L.pow.int_defined T (-k) ht, L.pow.int_defined C k hc, ?_⟩
  rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, zpow_neg, ← mul_assoc, ← mul_zpow,
    ← h, mul_zpow, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ ht), mul_one]

def rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder : CalculusRule :=
  { rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate with
    id := "integration.rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder"
    legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:5"
    conditions := [.int (.var "m"),
      .eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0)] }

private theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.conditions rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.body rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.result rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder, rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals] at hc hF ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "n" = n,
    env "f" = f, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨⟨k, rfl⟩, hbal, hc⟩ := hc
  obtain ⟨⟨⟨hx, hU⟩, -, hV⟩, hS⟩ := hF
  have hU2 := L.root_sq _ hU
  have hV2 := L.root_sq _ hV
  let U := e * I.root (a + b * P.pow x n) 2
  let V := f * I.root (c + d * P.pow x n) 2
  let C := a * e^2 - c * f^2
  have hprod : (U+V)*(U - V) = C * (1) := by
    dsimp [U, V, C]
    linear_combination e^2 * hU2 - f^2 * hV2 + (P.pow x n) * hbal
  have h := conjugate_power L k hprod (by simpa [C, sub_eq_add_neg] using hc) one_ne_zero
  refine ⟨⟨⟨⟨hx, hU⟩, hx, hV⟩, by simpa [U, V, sub_eq_add_neg] using h.1⟩, (by simpa [C, sub_eq_add_neg] using h.2.1), ?_⟩
  simp only [one_zpow, one_mul] at h
  calc
    _ = u * (P.pow C k * (P.pow (U - V) (-(k : K)))) := by
      simp only [C, U, V, sub_eq_add_neg]
      ring
    _ = _ := by rw [h.2.2]

theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder_holds_real : rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.HoldsForAllExponents .real :=
  rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder_of_laws InterpretationLaws.real

theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder_holds_complex : rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder_of_laws InterpretationLaws.complex)

def rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder : CalculusRule :=
  { rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate with
    id := "integration.rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder"
    legacyId := some "rubi:9 Miscellaneous/9.4 Miscellaneous integration rules:6"
    conditions := [.int (.var "m"),
      .eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2)))) (.int 0)] }

private theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.conditions rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.body rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.result rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder, rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals] at hc hF ⊢
  generalize env "u" = u, env "e" = e, env "a" = a, env "b" = b, env "n" = n,
    env "f" = f, env "c" = c, env "d" = d, env "m" = m at *
  obtain ⟨⟨k, rfl⟩, hbal, hc⟩ := hc
  obtain ⟨⟨⟨hx, hU⟩, -, hV⟩, hS⟩ := hF
  have hX := L.pow_ne hx
  have hU2 := L.root_sq _ hU
  have hV2 := L.root_sq _ hV
  let U := e * I.root (a + b * P.pow x n) 2
  let V := f * I.root (c + d * P.pow x n) 2
  let C := b * e^2 - d * f^2
  have hprod : (U+V)*(U - V) = C * (P.pow x n) := by
    dsimp [U, V, C]
    linear_combination e^2 * hU2 - f^2 * hV2 + hbal
  have hXn := L.shift (v := x) (e := (k : K)*n) (r := P.pow x n ^ k) k 0 hx rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have h := conjugate_power L k hprod (by simpa [C, sub_eq_add_neg] using hc) hX
  refine ⟨⟨hXn.1, ⟨⟨⟨hx, hU⟩, hx, hV⟩, by simpa [U, V, sub_eq_add_neg] using h.1⟩⟩, (by simpa [C, sub_eq_add_neg] using h.2.1), ?_⟩
  rw [hXn.2]
  calc
    _ = u * (P.pow C k * (P.pow x n ^ k * P.pow (U - V) (-(k : K)))) := by
      simp only [C, U, V, sub_eq_add_neg]
      ring
    _ = _ := by rw [h.2.2]

theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder_holds_real : rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.HoldsForAllExponents .real :=
  rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder_of_laws InterpretationLaws.real

theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder_holds_complex : rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder_of_laws InterpretationLaws.complex)

/-- Positive root arguments at m=1 and n=0. -/
def conjugateSample {K : Type} [Field K] (scale s : String) : K :=
  if s = "n" then 0 else if s = scale then 4 else 1

theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder_instance_real :
    (∀ c ∈ rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.conditions, ConditionHoldsWithPowers .real .real (conjugateSample "a") c) ∧
      ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update (conjugateSample "a") "x" x) rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.body := by
  constructor
  · have h : intValue? (1 : ℝ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    norm_num [rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder, conjugateSample, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, h]
  · have htwo : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    norm_num [rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder, rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate, conjugateSample, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, PrincipalDomain.complex, CalculusRule.varyingVariables,
      Real.rpow_zero, hx, htwo, Expr.variesWith, Expr.varList]
    exact Or.inl (by positivity)

theorem rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder_instance_complex :
    (∀ c ∈ rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex (conjugateSample "a") c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.varyingVariables (Function.update (conjugateSample "a") "x" x) rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.body := by
  constructor
  · have h : intValue? (1 : ℂ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    norm_num [rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder, conjugateSample, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, h]
  · have htwo : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    have hp : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hp] with x hx
    norm_num [rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder, rubi09_03Rule010FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate, conjugateSample, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex, CalculusRule.varyingVariables,
      Complex.cpow_zero, htwo, Complex.slitPlane_ne_zero hx, Complex.mem_slitPlane_iff,
      complex_sqrt_five, complex_sqrt_two_eq_ofReal_sqrt_two, Expr.variesWith, Expr.varList]
    exact ⟨Or.inr ⟨0, by norm_num⟩, Or.inl (by positivity)⟩

theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder_instance_real :
    (∀ c ∈ rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.conditions, ConditionHoldsWithPowers .real .real (conjugateSample "b") c) ∧
      ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update (conjugateSample "b") "x" x) rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.body := by
  constructor
  · have h : intValue? (1 : ℝ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    norm_num [rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder, conjugateSample, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, h]
  · have htwo : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    norm_num [rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder, rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate, conjugateSample, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, PrincipalDomain.complex, CalculusRule.varyingVariables,
      Real.rpow_zero, hx, htwo, Expr.variesWith, Expr.varList]
    exact Or.inl (by positivity)

theorem rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder_instance_complex :
    (∀ c ∈ rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex (conjugateSample "b") c) ∧
      ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.varyingVariables (Function.update (conjugateSample "b") "x" x) rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder.body := by
  constructor
  · have h : intValue? (1 : ℂ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    norm_num [rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder, conjugateSample, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, h]
  · have htwo : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    have hp : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hp] with x hx
    norm_num [rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerateAtAnyIntegerOrder, rubi09_03Rule011FunctionTimesPowerOfSqrtBinomialRewritingNondegenerate, conjugateSample, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex, CalculusRule.varyingVariables,
      Complex.cpow_zero, htwo, Complex.slitPlane_ne_zero hx, Complex.mem_slitPlane_iff,
      complex_sqrt_five, complex_sqrt_two_eq_ofReal_sqrt_two, Expr.variesWith, Expr.varList]
    exact ⟨Or.inr ⟨0, by norm_num⟩, Or.inl (by positivity)⟩

end OSR.Rubi
