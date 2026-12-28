module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_05.StatedRules001To022
import OSR.FractionalPower.PrincipalValues.Laws
import OSR.Rubi.Chapter01.Section01_02_03_05.ProofsPolynomialCuts
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.LogarithmSlopes
import OSR.Toolkit.PolynomialFactors

@[expose] public section

/-! # The quadratic-power recurrence with a logarithm and a principal constant weight -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads OSR.Rubi.Stated.Common Polynomial Filter Topology

local notation "rule" => rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction
local notation "quad" => Expr.app2 BinaryOperation.add (Expr.app2 BinaryOperation.add (Expr.var "a") (Expr.app2 BinaryOperation.mul (Expr.var "b") (Expr.var "x"))) (Expr.app2 BinaryOperation.mul (Expr.var "c") (Expr.pow (Expr.var "x") (Expr.int 2)))

private theorem quadratic_log_cut_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" [.ne (.var "c") (.int 0)] (rule).body [quad] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have hc0 : env "c" ≠ 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
    (hc _ (List.mem_singleton_self _)).2.2
  refine ⟨.of_forall fun v => ?_, ?_⟩
  · simp only [DefinedWithPowers, true_and, and_true]
    exact .inl ⟨rfl, 2, by simp [evalWithPowers], fun h => by omega⟩
  · refine (hasNonzeroDerivativeNear_polynomial (p := C (env "c") * X ^ 2 + C (env "b") * X + C (env "a"))
      (by rw [natDegree_quadratic hc0]; decide) t).congr ?_
    intro v
    simp [evalWithPowers, Function.update_apply, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast]
    ring

local macro "read_quadratic_recurrence" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction, ConditionHoldsWithPrincipalValues,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
    evalBodiesOffCuts, HaveValuesSomewhereOffCuts, evalBodies, evalBodiesAsFunctions, DefinedSomewhere,
    eval, evalArguments, Defined, DefinedArguments, evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.variesWith,
    Expr.varList, Expr.closed, FieldInterpretation.withHeadInterpretation, Function.update, PrincipalDomain.complex,
    undefinedOnBranchCutsOf, undefinedAtZerosOf, PowerExtension.complexWithHeads, PowerExtension.complex,
    assignmentWithIntegralValues, Complex.cpow_natCast, Complex.cpow_neg, Complex.cpow_one,
    -eventually_and, -eventually_const, -mul_eq_zero, -Complex.cpow_eq_zero_iff] $[$loc]?)

/-- The constant coefficient `c ^ p` uses the principal power; only the variable logarithm stays off its cut. -/
theorem rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction_holds_complex :
    rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.HoldsForAllExponentsWithHeads
      rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads .complex := by
  refine ⟨rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction_holds_off_all_cuts.1, fun E _ => ?_⟩
  let J := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := PrincipalValueLaws.complexWithHeads E
  have hc_ne (env : String → ℂ) (hc : ∀ c ∈ (rule).conditions, ConditionHoldsWithPrincipalValues J P .complex env c) : env "c" ≠ 0 := by
    have h := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact h.2.2.resolve_left (by simp [Expr.closed])
  refine ⟨?_, fun _ _ _ _ _ h => False.elim (List.not_mem_nil h), ?_⟩
  · intro _ env hc t hF
    have hd : ∀ᶠ v in 𝓝 t, DefinedWithPowers J P (Function.update env "x" v) (rule).body :=
      hF.mono fun _ => definedWithPowers_of_hasValueOffCuts L (by decide)
    have hh := quadratic_log_cut_thin E env (fun c he => by
      obtain rfl := List.mem_singleton.1 he
      exact ⟨trivial, trivial, by simpa [evalWithPowers] using hc_ne env hc⟩) t hd
    exact hh.mono fun _ h => h.mono fun _ hv => hasValueOffCuts_of_definedWithPowers L _ hv
  · intro env hc t hF
    have hn := hc_ne env hc
    have hd := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hS := hF.mono fun v hv => ((definedWithPowers_undefinedOnBranchCutsOf_complex (rule).body [quad]).1
      (definedWithPowers_of_hasValueOffCuts L (by decide) hv)).2 quad (List.mem_singleton_self _)
    read_quadratic_recurrence at hS hF hd ⊢
    let T (v : ℂ) := env "a" + env "b" * v + env "c" * v ^ 2
    let K := env "c" ^ env "p" * E.bind polynomialCoefficient.sym [fun v => E.fn "Pq" [v]]
      [E.bind polynomialDegree.sym [fun v => E.fn "Pq" [v]] []]
    have hT : HasDerivAt T (env "b" + 2 * env "c" * t) t := by
      refine ((((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).fun_add
        ((hasDerivAt_pow 2 t).const_mul (env "c"))).congr_deriv ?_
      push_cast
      ring
    refine ⟨(hF.and hS).mono (fun v hv => ?_), ?_⟩
    · have h0 : T v ≠ 0 := Complex.slitPlane_ne_zero hv.2.2
      exact ⟨⟨hv.1.1.1, ⟨hn, hd⟩, .inl hv.2.2, .inl (Complex.cpow_ne_zero_iff.mpr (.inl h0))⟩, hv.1.1.2⟩
    · intro Φ hΦ
      refine ⟨hS.mono (fun v hv => ⟨⟨hn, hd⟩, Complex.slitPlane_ne_zero hv.2⟩), ?_⟩
      have hcut : T t ∈ Complex.slitPlane := hS.self_of_nhds.2
      have h0 := Complex.slitPlane_ne_zero hcut
      have hA := (((IsLogarithmOn.complex_ln_slitPlane E).comp hT hcut).const_mul K).mul_const (2 : ℂ)⁻¹
      refine (hA.fun_add (hΦ.const_mul (2 : ℂ)⁻¹)).congr_deriv ?_
      change K * ((T t)⁻¹ * (env "b" + 2 * env "c" * t)) * 2⁻¹ +
        2⁻¹ * ((2 * E.fn "Pq" [t] + -(K * (env "b" + 2 * env "c" * t) * ((T t) ^ (env "p" + 1))⁻¹)) *
          (T t) ^ env "p") = E.fn "Pq" [t] * (T t) ^ env "p"
      rw [Complex.cpow_add _ _ h0, Complex.cpow_one]
      have hp0 : (T t) ^ env "p" ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl h0)
      field_simp
      ring

/-- A negative leading coefficient is allowed even when the exponent is `-1/2`. -/
theorem quadratic_log_reduction_principal_instance :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex
      rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads ∧
      let env : String → ℂ := fun k => if k = "a" then 4 else if k = "b" then 2 else if k = "c" then -1
        else if k = "p" then -(1 / 2) else 0
      (∀ c ∈ (rule).conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) ∧
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex (rule).varyingVariables env (undefinedOnBranchCutsOf (rule).body (rule).offCutComplex) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction_holds_complex.1
  let E' : HeadInterpretation ℂ := { E with fn := fun _ vs => 1 + 2 * vs.headD 0, fnDefined := fun _ _ => True }
  have h : E'.Admits HeadSemantics.complex rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads :=
    fun k hk m hm => by cases m <;> exact hE k hk _ hm
  have hP := h isPolynomial (by simp [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads]) _ rfl
  have hC := h polynomialCoefficient (by simp [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads]) _ rfl
  have hX := h polynomialDegree (by simp [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads]) _ rfl
  let f : PartialFunction ℂ := ⟨fun v => 1 + 2 * v, fun _ => True⟩
  have hv (v : ℂ) : f.val v = (C 1 + C 2 * X : ℂ[X]).eval v := by simp [f]
  have hf : IsPolynomialFunction f := ⟨_, fun v => ⟨trivial, hv v⟩⟩
  have hn : polynomialOfFunction f.val ≠ 0 := by
    rw [polynomialOfFunction_eq hv]
    intro e
    have := congrArg (Polynomial.eval (0 : ℂ)) e
    simp at this
  have hDegree := (hX.2 [f] []).2 ⟨hf, hn⟩
  have hCoeff := (coefficient_head_eq_polynomial_coeff hC hf _ (exponent_head_eq_natDegree hX f)).1
  refine ⟨E', h, ?_⟩
  norm_num [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction, ConditionHoldsWithPrincipalValues,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
    evalBodiesOffCuts, HaveValuesSomewhereOffCuts, evalBodies, evalBodiesAsFunctions, DefinedSomewhere,
    eval, evalArguments, Defined, DefinedArguments, evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.variesWith,
    Expr.varList, Expr.closed, FieldInterpretation.withHeadInterpretation, Function.update, PrincipalDomain.complex,
    undefinedOnBranchCutsOf, PowerExtension.complexWithHeads, PowerExtension.complex, E', Complex.slitPlane]
  exact ⟨(hP _ _).2 hf, hDegree, hCoeff⟩

end OSR.Rubi
