module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules011To052
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Binomial square-root expansions with arbitrary coefficient signs

The printed fourth root can fail over ℝ even though the source square root
is regular. Over ℂ its constant principal value needs no new selector.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def radicalNonzero : Condition :=
  .ne (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.int 0)

private theorem principal_radical_nonzero (env : String → ℂ) (ha : env "a" ≠ 0) (hb : env "b" ≠ 0) :
    ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex env radicalNonzero := by
  norm_num [radicalNonzero, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, PrincipalDomain.complex, Complex.cpow_neg_one,
    ha, hb, complex_sqrt_eq_zero, Expr.variesWith, Expr.varList, intValue?_eq_some_iff]

/-- At the written selectors, the extra square-root test is redundant over ℂ. -/
private theorem reduction_of_nonzero_coefficients {r : CalculusRule} (hs : r.shape = .antiderivRec)
    (ha : .ne (.var "a") (.int 0) ∈ r.conditions) (hb : .ne (.var "b") (.int 0) ∈ r.conditions)
    (h : ({r with conditions := r.conditions ++ [radicalNonzero]}).HoldsForAllExponents .complex) :
    r.HoldsForAllExponents .complex := by
  simp only [CalculusRule.HoldsForAllExponents, CalculusRule.HoldsOnDomain, hs] at h ⊢
  intro env hc t ht
  apply h env ?_ t ht
  intro c hc'
  simp only [List.mem_append, List.mem_singleton] at hc'
  rcases hc' with hc' | rfl
  · exact hc c hc'
  · exact principal_radical_nonzero env (by simpa [evalWithPowers, FieldInterpretation.complex] using (hc _ ha).2.2)
      (by simpa [evalWithPowers, FieldInterpretation.complex] using (hc _ hb).2.2)

private theorem source_positive_near_zero : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + -v ^ 8 :=
  (show ContinuousAt (fun v : ℝ => 1 + -v ^ 8) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))

namespace UnitWeightedBinomialExpansion

def inverseRadical : Expr :=
  .pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))

def xSquared : Expr := .pow (.var "x") (.int 2)

def signedWeights : List (String × Expr) :=
  [("I1", .app2 .mul (.app2 .add (.int 1) xSquared) inverseRadical),
   ("I2", .app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) xSquared)) inverseRadical)]

def combine (c d : Expr) : Expr :=
  .app2 .add (.app2 .mul (.app2 .div (.app2 .add c d) (.int 2)) (.var "I1"))
    (.app2 .mul (.app2 .div (.app2 .add c (.app2 .mul (.int (-1)) d)) (.int 2)) (.var "I2"))

end UnitWeightedBinomialExpansion

open UnitWeightedBinomialExpansion

/-- The original formula with the written selectors. -/
def rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_01_03_01Rule029OneOverSqrtBinomialExpansion with
    id := rubi01_01_03_01Rule029OneOverSqrtBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:29"
    conditions := [.ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

/-- At `a = 1, b = -1`, the fourth root in the written residual has no real value. -/
theorem rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then -1 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_01Rule029OneOverSqrtBinomialExpansion, List.head!]) ?_
  · real_defined [r, rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_01Rule029OneOverSqrtBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [source_positive_near_zero] with v hv
    real_defined [r, rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_01Rule029OneOverSqrtBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hv, (Real.sqrt_pos.2 hv).ne']
    linarith only [hv]
  · real_defined [r, rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_01Rule029OneOverSqrtBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!]
    intro z hz
    have hodd : (4 * z : ℤ) = 1 := by
      exact_mod_cast (show (4 : ℝ) * (z : ℝ) = 1 by linear_combination -4 * hz)
    omega

private theorem rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted_holds_with_radical_test {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" (rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted.conditions ++ [radicalNonzero])
      rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted.body rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted.result rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_01Rule029OneOverSqrtBinomialExpansion, radicalNonzero, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, ⟨H3, Hr⟩, Hz⟩ := hc
  have Hp : ∀ p, P.powDefined (b * a⁻¹) p := fun p =>
    L.root_pow _ p Hr fun h => Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨⟨H1, Or.inr (Hp _)⟩, H4, H5⟩, ⟨H1, Or.inr (Hp _)⟩, H4, H5⟩, ?_⟩
  ring

/-- The written expansion holds over ℂ without the redundant constant radicand condition. -/
theorem rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted_holds_complex :
    rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted.HoldsForAllExponents .complex :=
  reduction_of_nonzero_coefficients rfl (by simp [rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted]) (by simp [rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted])
    (holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>
      rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted_holds_with_radical_test (InterpretationLaws.turned_of_pos _ h0 h1))

/-- Replace the fractional coefficient split with the weights `1 + x²` and `1 - x²`. -/
def rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrintedWithUnitSplit : CalculusRule :=
  {rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted with
    id := rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted.id ++ "WithUnitSplit"
    result := combine (.int 1) (.int 0)
    integrals := signedWeights
    conditions := rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted.conditions }

/-- The unit-weight split has no new definedness conditions anywhere on the written real source. -/
theorem rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrintedWithUnitSplit_holds_real :
    rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrintedWithUnitSplit.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrintedWithUnitSplit, rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_01Rule029OneOverSqrtBinomialExpansion, signedWeights, combine, xSquared, inverseRadical,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Function.update_self, Function.update_of_ne,
    String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false, true_and, and_true,
    FieldInterpretation.real, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
    zpow_ofNat, zpow_neg, pow_one, neg_mul] at hF ⊢
  norm_num [DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff] at hF ⊢
  refine ⟨hF, ?_⟩
  ring

/-- The original formula with the written selectors. -/
def rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansion with
    id := rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansion.id ++ "AsPrinted"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I2"))))
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:52"
    conditions := [.ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

/-- At `a = 1, b = -1`, the fourth root in the written residual has no real value. -/
theorem rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then -1 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansion, List.head!]) ?_
  · real_defined [r, rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [source_positive_near_zero] with v hv
    real_defined [r, rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hv, (Real.sqrt_pos.2 hv).ne']
    linarith only [hv]
  · real_defined [r, rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!]
    intro z hz
    have hodd : (4 * z : ℤ) = 1 := by
      exact_mod_cast (show (4 : ℝ) * (z : ℝ) = 1 by linear_combination -4 * hz)
    omega

private theorem rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted_holds_with_radical_test {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" (rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted.conditions ++ [radicalNonzero])
      rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted.body rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted.result rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansion, radicalNonzero, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, ⟨H3, Hr⟩, Hz⟩ := hc
  have Hp : ∀ p, P.powDefined (b * a⁻¹) p := fun p =>
    L.root_pow _ p Hr fun h => Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨⟨H1, Or.inr (Hp _)⟩, H4, H5⟩, ⟨H1, Or.inr (Hp _)⟩, H4, H5⟩,
      ⟨⟨⟨H1, Or.inr (Hp _)⟩,
      mul_ne_zero (by norm_num) ((L.pow_ne (Hp _)))⟩, ⟨H1, Or.inr (Hp _)⟩,
      mul_ne_zero (by norm_num) ((L.pow_ne (Hp _)))⟩, ?_⟩
  have hx1 : P.pow (b * a⁻¹) 4⁻¹ ≠ 0 := (L.pow_ne (Hp _))
  generalize P.pow (b * a⁻¹) 4⁻¹ = X1 at *
  generalize I.root (a + b * x ^ 8) 2 = X2 at *
  field_simp
  ring

/-- The written expansion holds over ℂ without the redundant constant radicand condition. -/
theorem rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted_holds_complex :
    rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted.HoldsForAllExponents .complex :=
  reduction_of_nonzero_coefficients rfl (by simp [rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted]) (by simp [rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted])
    (holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>
      rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted_holds_with_radical_test (InterpretationLaws.turned_of_pos _ h0 h1))

/-- Replace the fractional coefficient split with the weights `1 + x²` and `1 - x²`. -/
def rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrintedWithUnitSplit : CalculusRule :=
  {rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted with
    id := rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted.id ++ "WithUnitSplit"
    result := combine (.int 0) (.int 1)
    integrals := signedWeights
    conditions := rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted.conditions }

/-- The unit-weight split has no new definedness conditions anywhere on the written real source. -/
theorem rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrintedWithUnitSplit_holds_real :
    rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrintedWithUnitSplit.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrintedWithUnitSplit, rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_02Rule052XSquaredOverSqrtBinomialExpansion, signedWeights, combine, xSquared, inverseRadical,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Function.update_self, Function.update_of_ne,
    String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false, true_and, and_true,
    FieldInterpretation.real, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
    zpow_ofNat, zpow_neg, pow_one, neg_mul] at hF ⊢
  norm_num [DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff] at hF ⊢
  refine ⟨hF, ?_⟩
  ring

/-- The original formula with the written selectors. -/
def rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansion with
    id := rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansion.id ++ "AsPrinted"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "c"))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.var "c"))) (.pow (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.var "I2"))))
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.7 P(x) (a+b x^n)^p.m:36"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 4)))) (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

/-- At `a = 1, b = -1`, the fourth root in the written residual has no real value. -/
theorem rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted
  let env : String → ℝ := fun s => if s = "b" then -1 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 0 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansion, List.head!]) ?_
  · real_defined [r, rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  · filter_upwards [source_positive_near_zero] with v hv
    real_defined [r, rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real,
      intValue?_eq_some_iff, Function.update, hv, (Real.sqrt_pos.2 hv).ne']
    linarith only [hv]
  · real_defined [r, rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansion, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!]
    intro z hz
    have hodd : (4 * z : ℤ) = 1 := by
      exact_mod_cast (show (4 : ℝ) * (z : ℝ) = 1 by linear_combination -4 * hz)
    omega

private theorem rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted_holds_with_radical_test {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" (rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted.conditions ++ [radicalNonzero])
      rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted.body rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted.result rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansion, radicalNonzero, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, ⟨H6, Hr⟩, Hz⟩ := hc
  have Hp : ∀ p, P.powDefined (b * a⁻¹) p := fun p =>
    L.root_pow _ p Hr fun h => Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H7, H8⟩ := hF
  refine ⟨⟨⟨⟨H4, Or.inr (Hp _)⟩, H7, H8⟩, ⟨H4, Or.inr (Hp _)⟩, H7, H8⟩,
      ⟨⟨⟨H4, Or.inr (Hp _)⟩, ⟨H4, Or.inr (Hp _)⟩,
      mul_ne_zero (by norm_num) ((L.pow_ne (Hp _)))⟩, ⟨H4, Or.inr (Hp _)⟩,
      ⟨H4, Or.inr (Hp _)⟩, mul_ne_zero (by norm_num) ((L.pow_ne (Hp _)))⟩,
      ?_⟩
  have hx1 : P.pow (b * a⁻¹) 4⁻¹ ≠ 0 := (L.pow_ne (Hp _))
  generalize P.pow (b * a⁻¹) 4⁻¹ = X1 at *
  generalize I.root (a + b * x ^ 8) 2 = X2 at *
  field_simp
  ring

/-- The written expansion holds over ℂ without the redundant constant radicand condition. -/
theorem rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted_holds_complex :
    rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted.HoldsForAllExponents .complex :=
  reduction_of_nonzero_coefficients rfl (by simp [rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted]) (by simp [rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted])
    (holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>
      rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted_holds_with_radical_test (InterpretationLaws.turned_of_pos _ h0 h1))

/-- Replace the fractional coefficient split with the weights `1 + x²` and `1 - x²`. -/
def rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrintedWithUnitSplit : CalculusRule :=
  {rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted with
    id := rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted.id ++ "WithUnitSplit"
    result := combine (.var "c") (.var "d")
    integrals := signedWeights
    conditions := rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted.conditions }

/-- The unit-weight split has no new definedness conditions anywhere on the written real source. -/
theorem rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrintedWithUnitSplit_holds_real :
    rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrintedWithUnitSplit.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrintedWithUnitSplit, rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansionAsPrinted, rubi01_01_03_07Rule036QuadraticBinomialOverSqrtBinomialExpansion, signedWeights, combine, xSquared, inverseRadical,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Function.update_self, Function.update_of_ne,
    String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false, true_and, and_true,
    FieldInterpretation.real, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
    zpow_ofNat, zpow_neg, pow_one, neg_mul] at hF ⊢
  norm_num [DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff] at hF ⊢
  refine ⟨hF, ?_⟩
  ring

end OSR.Rubi
