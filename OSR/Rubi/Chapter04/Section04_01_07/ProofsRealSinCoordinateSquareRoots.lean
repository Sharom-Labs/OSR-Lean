module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedOffCutSubstitution
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.SubstitutionRule
import OSR.Rubi.Chapter04.Section04_01_07.ProofsRules017To020OfPowerOfQuadraticBinomialInSinBySubstitution
import OSR.Rubi.Chapter04.Section04_01_07.ProofsRules024To025OfCosPowerAndPowerOfQuadraticBinomialInSinBySubstitution
import OSR.Rubi.Chapter04.Section04_01_07.ProofsRule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts

@[expose] public section
noncomputable section

/-! # Real sine-coordinate substitutions with an arbitrary binomial power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem cos_linear_excluded_points_are_isolated (E : HeadInterpretation ℝ)
    (cs : List Condition) (body : Expr) (hf : .ne (.var "f") (.int 0) ∈ cs) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" cs body
      [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] := by
  intro env hc t _ e he
  obtain rfl := List.mem_singleton.1 he
  have hf0 : env "f" ≠ 0 := by
    simpa [evalWithPowers] using (hc _ hf).2.2
  have h := (Real.hasDerivAt_cos (env "e" + env "f" * t)).comp t
    (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt
  have hn := eventually_ne_zero_of_hasDerivAt h (fun hz => mul_ne_zero
    (neg_ne_zero.2 (by
      intro hs
      change Real.cos (env "e" + env "f" * t) = 0 at hz
      have h := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
      rw [hs, hz] at h
      norm_num at h)) hf0)
  exact hn.mono fun v hv => ⟨by trivial, by simpa [evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hv⟩

/-- Use the positive square root of the squared cosine where the written chart exists. -/
def rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot : CalculusRule := { rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts with
  id := "integration.rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:37"
  offCutComplex := []
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] }

noncomputable def rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot.heads := rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads

theorem rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot.heads rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot.heads, rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads], fun E _ => ?_⟩
  refine ⟨cos_linear_excluded_points_are_isolated E _ _ (List.mem_of_getElem? (i := 1) rfl), ?_⟩
  exact rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E)
    nonzeroDerivativeMapsAreOpen_real (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] _ fun env _ x _ hp => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      have hC : Real.cos (env "e" + env "f" * x) ≠ 0 := by
        have h := hp (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (List.mem_singleton_self _)
        simpa [exprValue, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using h
      have h := sq_pos_of_ne_zero hC
      exact .inl (by simpa [exprValue, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using h))

theorem rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot_instance_real :
    let r := rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "p" then 1/2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot, rubi04_01_07Rule017PowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

/-- Use the positive square root of the squared cosine where the written chart exists. -/
def rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot : CalculusRule := { rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts with
  id := "integration.rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:40"
  offCutComplex := []
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] }

noncomputable def rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot.heads := rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads

theorem rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot.heads rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot.heads, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads], fun E _ => ?_⟩
  refine ⟨cos_linear_excluded_points_are_isolated E _ _ (List.mem_of_getElem? (i := 2) rfl), ?_⟩
  exact rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E)
    nonzeroDerivativeMapsAreOpen_real (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] _ fun env _ x _ hp => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      have hC : Real.cos (env "e" + env "f" * x) ≠ 0 := by
        have h := hp (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (List.mem_singleton_self _)
        simpa [exprValue, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using h
      have h := sq_pos_of_ne_zero hC
      exact .inl (by simpa [exprValue, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using h))

theorem rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot_instance_real :
    let r := rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" then 2 else if s = "p" then 1/2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot, rubi04_01_07Rule020SinPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

/-- Use the positive square root of the squared cosine where the written chart exists. -/
def rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot : CalculusRule := { rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts with
  id := "integration.rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:44"
  offCutComplex := [] }

noncomputable def rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot.heads := rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads

theorem rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot.heads rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot.heads, rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads], fun E _ => ?_⟩
  exact rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E)
    nonzeroDerivativeMapsAreOpen_real (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env _ x hF _ => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      have hC : Real.cos (env "e" + env "f" * x) ≠ 0 := by
        have hx := hF.self_of_nhds
        slope_values [rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hx
        exact (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hx.1
      have h := sq_pos_of_ne_zero hC
      exact .inl (by simpa [exprValue, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using h))

theorem rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot_instance_real :
    let r := rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" then 2 else if s = "p" then 1/2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot, rubi04_01_07Rule024CosPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

/-- Use the positive square root of the squared cosine where the written chart exists. -/
def rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot : CalculusRule := { rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts with
  id := "integration.rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:48"
  offCutComplex := [] }

noncomputable def rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot.heads := rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads

theorem rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot.heads rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot.heads, rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads], fun E _ => ?_⟩
  exact rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.realWithHeads E)
    nonzeroDerivativeMapsAreOpen_real (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env _ x hF _ => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      have hC : Real.cos (env "e" + env "f" * x) ≠ 0 := by
        have hx := hF.self_of_nhds
        slope_values [rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hx
        exact hx.1.1
      have h := sq_pos_of_ne_zero hC
      exact .inl (by simpa [exprValue, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using h))

theorem rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot_instance_real :
    let r := rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" then 2 else if s = "p" then 1/2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionWithRealSquareRoot, rubi04_01_07Rule028TanPowerTimesPowerOfQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane, hs, hc, ht, hs.ne', hc.ne', ht.ne']

end OSR.Rubi
