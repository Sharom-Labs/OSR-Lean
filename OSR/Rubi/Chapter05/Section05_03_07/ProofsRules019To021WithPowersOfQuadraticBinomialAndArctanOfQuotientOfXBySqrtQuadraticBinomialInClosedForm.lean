module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Functions
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

/-- The original rule fails over the reals at a=2, b=-1, c=1 and x=-1. -/
theorem rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm_not_antiderivativeHolds_real :
    ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm.conditions rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm.body rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm.result := by
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "b" then -1 else if s = "c" then 1 else 0
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined env (-1) ?_ ?_ ?_
  · intro c hc
    simp only [rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    rcases hc with rfl | rfl | rfl <;> norm_num [Condition.Holds, Defined, eval, FieldInterpretation.real, env, h2]
  · filter_upwards [isOpen_Ioo.mem_nhds (show (-5/4 : ℝ) < -1 ∧ (-1 : ℝ) < -3/4 by norm_num)] with w hw
    have hwlo : (-5/4 : ℝ) < w := hw.1
    have hwhi : w < (-3/4 : ℝ) := hw.2
    have hm : (w + 5/4) * (w + 3/4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hpos : 0 < 2 - w ^ 2 := by nlinarith
    have hw0 : w ≠ 0 := by linarith [hw.2]
    have hs : Real.sqrt (2-w^2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
    have hsa : Real.sqrt (2 + -w^2) ≠ 0 := by simpa [sub_eq_add_neg] using hs
    simp [rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm, Toolkit.sqrtOfAPlusBTimesXSquared, Toolkit.cxOverSqrtOfAPlusBTimesXSquared, Toolkit.arctanOfCxOverSqrtOfAPlusBTimesXSquared, Toolkit.reciprocalExpression, Toolkit.squareExpression, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.variableX, Toolkit.variableExpression, Defined, eval, FieldInterpretation.real, env, Function.update, h2, hm1, hw0, hsa, show w ^ 2 ≤ 2 by linarith [hpos]]
  · have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
    simp [rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm, Toolkit.sqrtOfAPlusBTimesXSquared, Toolkit.cxOverSqrtOfAPlusBTimesXSquared, Toolkit.arctanOfCxOverSqrtOfAPlusBTimesXSquared, Toolkit.reciprocalExpression, Toolkit.squareExpression, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.variableX, Toolkit.variableExpression, Defined, eval, FieldInterpretation.real, env, Function.update, h2, hm1]

/-- Counterexample: at a = 2, b = -1, c = 1, and x = -1 the conditions hold and the integrand has a value near x, but arctan(c x/√(a + b x²)) is negative, so its logarithm in the result has no real value. `rule19_corrected` has ln|u|. -/
theorem rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm_not_holds_real_integer_exponents : ¬ CalculusRule.HoldsForIntegerExponentsWithHeads rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm.heads rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm .real := fun h =>
  rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm_not_antiderivativeHolds_real (h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm.heads]))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:21"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "m")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.pow (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "m"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9714
  description := "RUBI 5.3.7 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:21" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#21"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.body rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.result
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, FieldInterpretation.real.root z n = Real.sqrt z := fun _ _ => rfl
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real _ (.app2 .mul (.pow (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [droot, Real.sqrt_eq_zero', rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, hkm, hm1, h2] at h0
  have hem : env "m" = (km : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.real.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.real.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.real.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.real.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [droot, Real.sqrt_eq_zero', rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, hm1, h2, hem,
      FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc0
  have hc1 := hcs (.ne (.var "m") (.int (-1))) (by simp [rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  have hc2 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  try simp only [hem] at hc0 hc1 hc2
  refine ⟨?_, ?_, ?_⟩
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', eval, IsDifferentiable, Expr.varList, hm1, h2, hc2, hem, hqm2]
    rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : -2 ≤ km := by omega); (try have : ¬ km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : -1 ≤ km := by omega); (try have : ¬ km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> simp_all
  · simp [droot, Real.sqrt_eq_zero', Defined, eval, hm1, h2, hc2, hem, hqm2]
    rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : -2 ≤ km := by omega); (try have : ¬ km < -2 := by omega); (try have : km + -1 < 0 := by omega); (try have : -1 ≤ km := by omega); (try have : ¬ km < -1 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> simp_all
  · simp [droot, rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hn21, hem, hqm2, FieldInterpretation.toInt?_cast]
    try casesm* _ ∧ _
    field_simp
    grind

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.7 #21: closed form. -/
theorem rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (atc : ArctanDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions
      rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.body rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  have hv1 : b = -c ^ 2 := by linear_combination he1
  subst hv1
  clear he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x * (I.root (a + (-c ^ 2) * x ^ 2) 2)⁻¹) ^ 2 = 0 ∨
    P.powDefined (1 + (c * x * (I.root (a + (-c ^ 2) * x ^ 2) 2)⁻¹) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbbu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds)
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbfu0 := ic.radicand_ne_zero_of_root_ne_zero hba.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds)
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.arctan (c * x * (I.root (a + (-c ^ 2) * x ^ 2) 2)⁻¹))
    (m + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp_div (f := fun v => I.arctan (c * v *
    (I.root (a + (-c ^ 2) * v ^ 2) 2)⁻¹)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => c * v * (I.root (a + (-c ^ 2) * v ^ 2) 2)⁻¹)
    (atc.arctan _ hbc.self_of_nhds) (((hasDerivAt_id' t).const_mul _).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => a + (-c ^ 2) * v ^ 2) (ic.root _ hba.self_of_nhds hbfu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbb0)))).mul_const
    _).congr_deriv ?_
  have hp1 : P.pow (I.arctan (c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)) (m + 1) = P.pow
    (I.arctan (c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)) m *
    (I.arctan (c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hbci hd1 hp1
  generalize P.pow (I.arctan (c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)) (m + 1) = W1 at *
  generalize P.pow (I.arctan (c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)) m = W2 at *
  generalize I.arctan (c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹) = z1 at *
  generalize I.root (a + (-c ^ 2) * t ^ 2) 2 = z2 at *
  have hfa1 : 1 + (c * t * z2⁻¹) ^ 2 = 1 + (c * t) ^ 2 * z2⁻¹ ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (c * t) ^ 2 * z2⁻¹ ^ 2 = zW at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real : rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_07Rule021PowerOfArctanOfQuotientOfXBySqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArctanDerivativeLaws.real

end

end OSR.Rubi
