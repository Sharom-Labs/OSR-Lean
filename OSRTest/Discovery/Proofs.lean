import OSR.FractionalPower.PrincipalValues.Statement
import OSRTest.Discovery.Stated
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.NoCommonDomain
import OSR.Toolkit.OffCutThin

/-! Fixture proofs of `OSRTest/Discovery.lean` (the `proofs_module` of every fixture row). -/

namespace OSRTest.Discovery.Fix

open OSR OSR.Calculus

theorem good_holds_real_integer_exponents : CalculusRule.HoldsForIntegerExponentsWithHeads good.heads good .real := OSRTest.CoreV2.r91n12_holds

/-- False for `a = 2`, `u = 1`: the result is off by a factor of `a`. -/
theorem bad_not_holds_real_integer_exponents : ¬ CalculusRule.HoldsForIntegerExponentsWithHeads bad.heads bad .real :=
  OSRTest.CoreV2.r91n12Wrong_refuted

/-- Must fail: the right name with the wrong type. -/
theorem wrongType_holds_real_integer_exponents : CalculusRule.HoldsForIntegerExponentsWithHeads [] wrongType .real := OSRTest.CoreV2.r91n12_holds

-- Must fail: a counterexample without a docstring.
theorem noDoc_not_holds_real_integer_exponents : ¬ CalculusRule.HoldsForIntegerExponentsWithHeads noDoc.heads noDoc .real :=
  OSRTest.CoreV2.r91n12Wrong_refuted

/-- -/
theorem emptyDoc_not_holds_real_integer_exponents : ¬ CalculusRule.HoldsForIntegerExponentsWithHeads emptyDoc.heads emptyDoc .real :=
  OSRTest.CoreV2.r91n12Wrong_refuted

/-- Must fail: the name of a proof, but not its statement. -/
theorem vacuous_holds_real_integer_exponents : True := trivial

/-- Must fail: a v1 statement of a rule with excluded points. -/
theorem excluded_holds_real_integer_exponents : excluded.Holds .real := by
  intro env _ t _
  exact ⟨.of_forall fun _ => trivial, by simpa [excluded, eval] using hasDerivAt_id' t⟩

open OSR.FractionalPower OSR.Toolkit Filter Topology

theorem holds_off (E : HeadInterpretation ℝ) (es : List OSR.Expr) :
    AntiderivativeHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" [] (undefinedOnBranchCutsOf (.int 1) es)
      (.var "x") := fun env _ t _ =>
  ⟨.of_forall fun _ => trivial, by simpa [evalWithPowers_undefinedOnBranchCutsOf, evalWithPowers] using hasDerivAt_id' t⟩

theorem offCutThin_branch_cuts_thin_real : offCutThin.OffCutThinReal offCutThin.heads := by
  intro E _ env _ t _
  refine (mem_closure_iff_frequently.1 (dense_compl_singleton (0 : ℝ) t)).mono fun s hs => ?_
  filter_upwards [isOpen_ne.mem_nhds hs] with v hv
  exact (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨trivial, by
    simpa [offCutThin, DefinedWithPowers, evalWithPowers] using mul_self_pos.2 hv⟩

theorem offCutThin_holds_real : CalculusRule.HoldsForAllExponentsWithHeads offCutThin.heads offCutThin .real :=
  ⟨by simp [AllHeadsHaveMeaning, offCutThin.heads], fun E hE =>
    ⟨(offCutThin_branch_cuts_thin_real E hE).branchCutsLeaveAPoint, holds_off E _⟩⟩

theorem half_covers (E : HeadInterpretation ℝ) : BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" []
    (.int 1) [.var "x"] := fun env _ _ => ⟨1, by
  filter_upwards [lt_mem_nhds (zero_lt_one (α := ℝ))] with v hv
  exact (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨trivial, by simpa [DefinedWithPowers, evalWithPowers] using hv⟩⟩

theorem offCutHalf_holds_real : CalculusRule.HoldsForAllExponentsWithHeads offCutHalf.heads offCutHalf .real :=
  ⟨by simp [AllHeadsHaveMeaning, offCutHalf.heads], fun E _ => ⟨half_covers E, holds_off E _⟩⟩

/-- What `offCutHalf` leaves out does contain an interval. -/
theorem offCutHalf_not_thin : ¬ offCutHalf.OffCutThinReal offCutHalf.heads := fun h => by
  obtain ⟨s, h1, h2⟩ := ((h HeadInterpretation.none (by simp [HeadInterpretation.Admits, offCutHalf.heads]) (fun _ => 0)
    (by simp [offCutHalf, offCutThin]) (-1 : ℝ) (.of_forall fun _ => trivial)).and_eventually
      (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).exists
  have h3 := ((definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h1.self_of_nhds).2 (.var "x")
    (by simp [offCutHalf])
  simp [evalWithPowers, DefinedWithPowers, offCutHalf, offCutThin] at h3
  linarith

theorem offCutHalfWrong_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads offCutHalfWrong.heads offCutHalfWrong .real :=
  ⟨by simp [AllHeadsHaveMeaning, offCutHalfWrong.heads], fun E _ => ⟨half_covers E, holds_off E _⟩⟩

/-- Must fail: the right name for the weaker statement. -/
theorem offCutHalfWrong_branch_cuts_thin_real (E : HeadInterpretation ℝ) : BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E)
    (PowerExtension.realWithHeads E) "x" [] (.int 1) [.var "x"] := half_covers E

/-- Must fail: the rule itself is not proved. -/
theorem offCutUnproved_branch_cuts_thin_real : offCutUnproved.OffCutThinReal offCutUnproved.heads :=
  offCutThin_branch_cuts_thin_real

theorem noCommon_no_common_real_domain : noCommon.NoCommonRealDomain [] := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF ⟨w, hw, hG, _⟩ => ?_
  have hx : w "x" = v := by rw [hw "x" (by simp [noCommon])]; simp [noCommon]
  simp [noCommon, DefinedWithPowers, evalWithPowers, hx, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real] at hF hG
  linarith

/-- Not exported: the rule is not applicable over ℝ. -/
theorem noCommon_not_holds_real_integer_exponents : ¬ noCommon.Holds .real := by
  intro h
  have h1 := (h (fun _ => 1) (by simp [noCommon]) (1 : ℝ) (by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    simpa [noCommon, Defined, eval, FieldInterpretation.real] using hv)).1.self_of_nhds
  simp [noCommon, Defined, eval, FieldInterpretation.real] at h1
  linarith

/-- Must fail: the right name with the wrong type. -/
theorem noCommonWrong_no_common_real_domain : noCommon.NoCommonRealDomain [] :=
  noCommon_no_common_real_domain

end OSRTest.Discovery.Fix
