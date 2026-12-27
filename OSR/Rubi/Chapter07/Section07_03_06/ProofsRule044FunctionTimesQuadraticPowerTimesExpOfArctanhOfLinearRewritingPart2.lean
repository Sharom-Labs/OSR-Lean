module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules041To047OfExpOfArctanhOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.OppositeArguments

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs over ℂ off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `(k z) ^ p = k ^ p z ^ p` for an integer `p`, or for `k > 0`. -/
theorem Section07_03_06.mul_cpow_of_int_or_pos {k z p : ℂ} (h : (∃ m : ℤ, p = m) ∨ 0 < k.re ∧ k.im = 0) :
    (k * z) ^ p = k ^ p * z ^ p := by
  rcases h with ⟨m, rfl⟩ | ⟨h1, h2⟩
  · simp only [Complex.cpow_intCast, mul_zpow]
  · refine Complex.mul_cpow ?_ p
    rw [Complex.arg_eq_zero_iff.2 ⟨h1.le, h2⟩, zero_add]
    exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩

/-- `Section07_03_06.exponentialExpression (n arctanh w) = (1 + w) ^ (n / 2) (1 - w) ^ (- n / 2)`. -/
theorem Section07_03_06.exp_mul_arctanh {w : ℂ} (n : ℂ) (h : 1 + w ≠ 0 ∧ 1 - w ≠ 0) :
    Complex.exp (n * ComplexFunctions.arctanh w) = (1 + w) ^ (n * 2⁻¹) * ((1 - w) ^ (n * 2⁻¹))⁻¹ := by
  rw [Complex.cpow_def_of_ne_zero h.1, Complex.cpow_def_of_ne_zero h.2, ← Complex.exp_neg,
    ← Complex.exp_add]
  congr 1
  simp only [ComplexFunctions.arctanh]
  ring

/-- 7.3.6 #44 over `ℂ` off the branch cuts of `arctanh (a + b x)`. -/
def rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts : CalculusRule := {rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting with
  id := rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting.id ++ "AwayFromBranchCuts"
  conditions := rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting.conditions.take 3 ++ [.ne (.var "b") (.int 0), .ne (.var "c") (.int 0)]
  offCutComplex := [.app2 .add (.int 1) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))),
    .app2 .sub (.int 1) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))]}

def rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts.heads rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts.heads])
    (fun E _ => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t _ e he => ?_) fun E _ env hcs t hF hD => ?_
  · have hb : env "b" ≠ 0 := by
      have h := hcs _ (List.mem_of_getElem? (i := 3) rfl)
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h
    simp only [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨.of_forall fun v => by simp [DefinedWithPowers],
        (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add (1 + env "a")).congr fun v => ?_⟩
      simp [evalWithPowers, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting]
      ring
    · refine ⟨.of_forall fun v => by simp [DefinedWithPowers],
        (((HasNonzeroDerivativeNear.var t).const_mul (neg_ne_zero.2 hb)).const_add (1 - env "a")).congr fun v => ?_⟩
      simp [evalWithPowers, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting]
      ring
  have L := InterpretationLaws.complex_away_from_log_cut E
  have c1 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hcs _ (List.mem_of_getElem? (i := 0) rfl))
  have c2 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hcs _ (List.mem_of_getElem? (i := 1) rfl))
  have c3 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hcs _ (List.mem_of_getElem? (i := 2) rfl))
  have c4 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hcs _ (List.mem_of_getElem? (i := 3) rfl))
  have c5 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hcs _ (List.mem_of_getElem? (i := 4) rfl))
  clear hcs
  simp only [rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts, rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, forall_eq_or_imp, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF hD ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed, assignmentWithIntegralValues] at c1 c2 c3 c4 c5 hF hD ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "p" = p, env "u" = u at *
  have hB : ¬1 + -a ^ 2 = 0 := fun h => mul_ne_zero (pow_ne_zero 2 c4) c5 <| by
    rw [h] at c2
    linear_combination c2
  have hκ := mul_ne_zero c5 (inv_ne_zero hB)
  have hd : d * (1 + -a ^ 2) = -(2 * a * b * c) := by
    apply mul_left_cancel₀ c4
    linear_combination (1 + -a ^ 2) * c1 + 2 * a * c2
  have hp : (∃ k : ℤ, p = k) ∨ 0 < (c * (1 + -a ^ 2)⁻¹).re ∧ (c * (1 + -a ^ 2)⁻¹).im = 0 := by
    refine c3.imp_right fun h => ?_
    have h := h.2
    simp only [complexAwayFromLogCut, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at h
    simpa [and_comm, eq_comm] using h
  have slit : ∀ᶠ v in 𝓝 t, 1 + -a + -(b * v) ∈ Complex.slitPlane ∧
      1 + a + b * v ∈ Complex.slitPlane := by
    filter_upwards [hD.1, hD.2] with v h1 h2
    exact ⟨by convert h2 using 1; ring, by convert h1 using 1; ring⟩
  have hκp : (powerAwayFromLogCut E).powDefined (c * (1 + -a ^ 2)⁻¹) p :=
    hp.symm.imp (fun h => .inl h.1) fun h => ⟨hκ, h⟩
  refine ⟨⟨slit.mono fun v h => .inl h.1, slit.mono fun v h => .inl h.2⟩, fun Φ hΦ => ⟨⟨hB, hκp⟩, ?_⟩⟩
  refine (hΦ.const_mul _).congr_deriv ?_
  obtain ⟨sA, sB⟩ := slit.self_of_nhds
  have hA0 := Complex.slitPlane_ne_zero sA
  have hB0 := Complex.slitPlane_ne_zero sB
  have eQ : c + d * t + e * t ^ 2 =
      c * (1 + -a ^ 2)⁻¹ * ((1 + -a + -(b * t)) * (1 + a + b * t)) := by
    field_simp
    linear_combination t * hd + t ^ 2 * c2
  have f1 : 1 - (a + b * t) = 1 + -a + -(b * t) := by ring
  have f2 : 1 + (a + b * t) = 1 + a + b * t := by ring
  have eS : ((1 + -a + -(b * t)) * (1 + a + b * t)) ^ p =
      (1 + -a + -(b * t)) ^ p * (1 + a + b * t) ^ p := by
    refine mul_cpow_of_im_opposite_signs p sA sB ?_
    have : (1 + -a + -(b * t)).im = -(1 + a + b * t).im := by simp; ring
    rw [this]
    rcases le_total 0 (1 + a + b * t).im with h | h
    · exact .inr ⟨by linarith, h⟩
    · exact .inl ⟨by linarith, h⟩
  have key := Section07_03_06.exp_mul_arctanh (w := a + b * t) n ⟨by rwa [f2], by rwa [f1]⟩
  rw [f1, f2] at key
  change (c * (1 + -a ^ 2)⁻¹) ^ p * (u * (1 + -a + -(b * t)) ^ (p + -(n * 2⁻¹)) *
      (1 + a + b * t) ^ (p + n * 2⁻¹)) =
    u * (c + d * t + e * t ^ 2) ^ p * Complex.exp (n * ComplexFunctions.arctanh (a + b * t))
  rw [key, eQ, Section07_03_06.mul_cpow_of_int_or_pos hp, eS, Complex.cpow_add _ _ hA0, Complex.cpow_neg,
    Complex.cpow_add _ _ hB0]
  ring

theorem rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts.heads rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule044FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingAwayFromBranchCuts_holds_off_all_cuts

end OSR.Rubi
