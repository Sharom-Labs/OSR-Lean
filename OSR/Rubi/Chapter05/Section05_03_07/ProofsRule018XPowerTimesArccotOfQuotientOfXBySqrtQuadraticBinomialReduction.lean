module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Functions
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 17269
  description := "RUBI 5.3.7 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent:18" "5 Inverse trig functions/5.3 Inverse tangent/5.3.7 Miscellaneous inverse tangent.m#18"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate_holds_real_integer_exponents : rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate.conditions rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate.body rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate.result rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate.integrals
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
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app1 .arctan (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate.integrals.head!.2) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [droot, Real.sqrt_eq_zero', rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate, Defined, eval, hkm, hm1, h2] at h0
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
  simp [droot, Real.sqrt_eq_zero', rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate, Defined, eval, hm1, h2, hem,
      FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc0
  have hc1 := hcs (.ne (.var "m") (.int (-1))) (by simp [rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  have hc2 := hcs (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  try simp only [hem] at hc0 hc1 hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2, hem]
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', eval, IsDifferentiable, Expr.varList, hm1, h2, hc2, hem, hqm2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', Defined, eval, hm1, h2, hc2, hem, hqm2]
    simp_all
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2, hc2, hem, hqm2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate, Defined, eval, hm1, h2, hc2, hem, hqm2]
    simp_all
  · simp [droot, rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hn21, hem, hqm2, FieldInterpretation.toInt?_cast]
    have hz0 : (env "d" * t) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "d" * t) ^ (km + 1) = (env "d" * t) ^ (km) * (env "d" * t) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "d" * t)) (km) 1 hz0
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    try generalize (env "d" * t) ^ (km) = P0
    try casesm* _ ∧ _
    field_simp
    grind

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.7 #18: raising `m` by 1. -/
theorem rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate.conditions
      rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate.body rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate.result
      rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  have hv1 : b = -c ^ 2 := by linear_combination he1
  subst hv1
  clear he1
  have hbei : ∀ᶠ x in 𝓝 t, ¬1 + (c * x * (I.root (a + (-c ^ 2) * x ^ 2) 2)⁻¹)⁻¹ ^ 2 = 0 ∨
    P.powDefined (1 + (c * x * (I.root (a + (-c ^ 2) * x ^ 2) 2)⁻¹)⁻¹ ^ 2) (-1) :=
    hbe.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbcu0 := ic.radicand_ne_zero_of_root_ne_zero hbb.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds)
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  obtain ⟨⟨hbda0, hbdb0⟩, hbdc0⟩ :=
    hbd.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbei0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbei.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v =>
    (c * v * (I.root (a + (-c ^ 2) * v ^ 2) 2)⁻¹)⁻¹) (atc.arctan _ hbe.self_of_nhds)
    ((((hasDerivAt_id' t).const_mul _).fun_mul ((hasDerivAt_fun_comp (f := fun v => a + (-c ^ 2) * v ^ 2)
    (ic.root _ hbb.self_of_nhds hbcu0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv hbc0)).fun_inv (by grind)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbei hd1 h1 hp1
  generalize I.arctan ((c * t * (I.root (a + (-c ^ 2) * t ^ 2) 2)⁻¹)⁻¹) = z1 at *
  generalize I.root (a + (-c ^ 2) * t ^ 2) 2 = z2 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) m = W2 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbdc_z2 : z2 ≠ 0 := by
    rintro rfl
    simp at hbdc0
  generalize hz9 : 1 + (c * t * z2⁻¹)⁻¹ ^ 2 = z9 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz9
  grind

theorem rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate_holds_real : rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_07Rule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArctanDerivativeLaws.real

end

end OSR.Rubi
