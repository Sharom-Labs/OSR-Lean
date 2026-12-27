module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules041To047OfExpOfArctanhOfLinear
public import OSR.Toolkit.NoCommonDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_03_06.ProofsRules030To047ByRewriting -- shake: keep (proof discovery)
import OSR.Toolkit.BranchCutResult

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6, rule 47: `exp (n arccoth (a x))` for an even integer `n`

Over `ℝ` the two sides never both have a value.  Over `ℂ` the rule holds off the branch cuts of
`arctanh (a x)`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `arctanh (1/(a x))` is real for `|a x| > 1` and `arctanh (a x)` for `|a x| < 1`. -/
theorem rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting_no_common_real_domain_without_conditions :
    CalculusRule.NoCommonRealDomain [] {rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting with conditions := []} := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, -, hI⟩ := hO
  have hI := hI _ (List.mem_singleton_self _)
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting])]; simp [rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting])]; simp [rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting]
  simp only [rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting, List.lookup] at hF hI
  simp only [DefinedWithPowers, evalWithPowers, ha, hx, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hI
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hF hI
  have h3 : env "a" * v ≠ 0 := mul_ne_zero hF.1.1 hF.1.2
  rw [← mul_inv_rev] at hF
  generalize env "a" * v = z at *
  have h1 : z ^ 2 < 1 := by nlinarith [hI.1, hI.2]
  have h2 : (z⁻¹) ^ 2 < 1 := by nlinarith [hF.2.1, hF.2.2]
  have h4 : z ^ 2 * (z⁻¹) ^ 2 = 1 := by field_simp
  nlinarith [sq_nonneg z, sq_nonneg z⁻¹]

/-- No point has a real value of both sides. -/
theorem rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting_no_common_real_domain : rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting.NoCommonRealDomain [] :=
  rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting_no_common_real_domain_without_conditions.variant ⟨rfl, rfl, rfl, rfl, rfl⟩ (List.nil_subset _)

/-- `Section07_03_06.exponentialExpression (2 k arctanh u) = ((1 + u)/(1 - u)) ^ k` for an integer `k`. -/
theorem Section07_03_06.exp_two_mul_arctanh {u : ℂ} (h : 1 + u ≠ 0 ∧ 1 - u ≠ 0) (k : ℤ) :
    Complex.exp (2 * k * ComplexFunctions.arctanh u) = ((1 + u) / (1 - u)) ^ k := by
  have e : 2 * (k : ℂ) * ComplexFunctions.arctanh u = k * (Complex.log (1 + u) - Complex.log (1 - u)) := by
    simp only [ComplexFunctions.arctanh]
    ring
  rw [e, Complex.exp_int_mul, Complex.exp_sub, Complex.exp_log h.1, Complex.exp_log h.2]

/-- `Section07_03_06.exponentialExpression (2 k arccoth z) = (-1)^k exp (2 k arctanh z)` for an integer `k`. -/
theorem Section07_03_06.exp_two_mul_arccoth {z : ℂ} (hz : z ≠ 0) (h : 1 + z ≠ 0 ∧ 1 - z ≠ 0) (k : ℤ) :
    Complex.exp (2 * k * ComplexFunctions.arctanh z⁻¹) = (-1) ^ k * Complex.exp (2 * k * ComplexFunctions.arctanh z) := by
  have h1 : 1 + z⁻¹ = (1 + z) / z := by field_simp; ring
  have h2 : 1 - z⁻¹ = -(1 - z) / z := by field_simp; ring
  rw [exp_two_mul_arctanh h, exp_two_mul_arctanh, ← mul_zpow, h1, h2]
  · congr 1
    have := h.2
    field_simp
  · rw [h1, h2]
    exact ⟨div_ne_zero h.1 hz, div_ne_zero (neg_ne_zero.2 h.2) hz⟩

/-- 7.3.6 #47 over `ℂ` off the branch cuts of `arctanh (a x)`. -/
def rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts : CalculusRule := {rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting with
  id := rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0)]
  offCutComplex := [.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x")),
    .app2 .sub (.int 1) (.app2 .mul (.var "a") (.var "x"))]}

def rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts.heads rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t _ e he => ?_) fun E _ env hcs t hF hD => ?_
  · have ha : env "a" ≠ 0 := by
      have h := hcs _ (List.mem_of_getElem? (i := 1) rfl)
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h
    simp only [rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨.of_forall fun v => by simp [DefinedWithPowers],
        (((HasNonzeroDerivativeNear.var t).const_mul ha).const_add 1).congr fun v => ?_⟩
      simp [evalWithPowers, rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts, rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting]
    · refine ⟨.of_forall fun v => by simp [DefinedWithPowers],
        (((HasNonzeroDerivativeNear.var t).const_mul (neg_ne_zero.2 ha)).const_add 1).congr fun v => ?_⟩
      simp [evalWithPowers, rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts, rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting, sub_eq_add_neg]
  have L := InterpretationLaws.complex_away_from_log_cut E
  have c0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hcs _ (List.mem_of_getElem? (i := 0) rfl))
  clear hcs
  simp only [rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts, rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, forall_eq_or_imp, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF hD ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed, assignmentWithIntegralValues] at c0 hF hD ⊢
  generalize env "a" = a, env "n" = n, env "u" = u at *
  obtain ⟨k, hk⟩ := c0
  obtain ⟨⟨ha, hx⟩, -⟩ := hF
  have hn : n = 2 * k := by rw [← hk]; ring
  have hk' : (powerAwayFromLogCut E).pow (-1) (n * 2⁻¹) = (-1) ^ k := by
    rw [hk]
    exact Complex.cpow_intCast _ _
  have m1 : (-1 : ℂ) ≠ 0 := by norm_num
  refine ⟨hD.1.and hD.2, fun Φ hΦ => ⟨.inr ⟨m1, k, hk⟩, ?_⟩⟩
  rw [hk']
  refine (hΦ.const_mul _).congr_deriv ?_
  have key := Section07_03_06.exp_two_mul_arccoth (mul_ne_zero ha hx.self_of_nhds)
    ⟨Complex.slitPlane_ne_zero hD.1.self_of_nhds, Complex.slitPlane_ne_zero hD.2.self_of_nhds⟩ k
  change (-1) ^ k * (u * Complex.exp (n * ComplexFunctions.arctanh (a * t))) =
    u * Complex.exp (n * ComplexFunctions.arctanh (t⁻¹ * a⁻¹))
  rw [← mul_inv_rev, hn, key]
  ring

theorem rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts.heads rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts_holds_off_all_cuts

theorem rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts_no_common_real_domain :
    rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts.NoCommonRealDomain rubi07_03_06Rule047FunctionTimesExpOfArccothRewritingAwayFromBranchCuts.heads :=
  rubi07_03_06Rule047FunctionTimesExpOfArccothRewriting_no_common_real_domain_without_conditions.variant ⟨rfl, rfl, rfl, rfl, rfl⟩ (List.nil_subset _)

end OSR.Rubi
