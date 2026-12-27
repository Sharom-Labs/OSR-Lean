module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_11.StatedRules001To024
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.Syntax
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "p", "m", "n", "q"]
  conditions := [.int (.var "n"),
    .ge (.var "m") (.var "n"),
    .eq (.var "q") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)]
  priority := 18025
  description := "RUBI 4.3.11 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:19" "4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p.m#19"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hq] at h
  have eq := (intValue?_eq_some_iff _ _).mp hq
  have idx0 : intValue? (((((m:ℝ) + (-1*(n:ℝ))) + 1) + -1) : ℝ) = some (m - n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((((m:ℝ) + (-1*(n:ℝ))) + 1) : ℝ) = some (m - n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + (-1*(n:ℝ))) : ℝ) = some (m - n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (((p:ℝ) + -1) : ℝ) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? ((q:ℝ) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx13 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx14 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx15 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  have guard1 := hcs (rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate])
  norm_num [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have bound1 : n ≤ m := by nextBound guard1
  have guard2 := hcs (rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate])
  norm_num [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have guard3 := hcs (rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.conditions[3]!) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate])
  norm_num [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have intGuard2 : (q : ℤ) = 1 := by exact_mod_cast guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have nonzeroN : n ≠ 0 := by grind
  have domN : n < 0 → t ≠ 0 := by grind -ring
  have leMN : n ≤ m := by omega
  have liftMN : t^(m + -n + 1) = t^(m + -n)*t := by
    simpa only [pow_one, Nat.cast_one] using zpow_add_int t (m + -n) 1 (Or.inr (by omega))
  have joinMN : t^m = t^(m + -n) * t^(n + -1) * t := by
    by_cases ht : t=0
    · have hnn : ¬n<0 := fun hh => domN hh ht
      have hnpos : 0 < n := by omega
      have hmpos : m ≠ 0 := by omega
      simp [ht,zero_zpow _ hmpos]
    · rw [← zpow_add₀ ht, ← zpow_add_one₀ ht]; congr 1; omega
  generalize (env "a" + (env "b" * (t^n))) = Z at *
  simp only [intGuard2, zpow_one]
  have dom1 : (RealFunctions.sec Z) ≠ 0 ∨ 0 ≤ (p + (-1)) := by nextDom
  have power1_1 : (RealFunctions.sec Z)^p = (RealFunctions.sec Z)^(p + (-1)) * (RealFunctions.sec Z)^1 := by
    exact (congrArg (fun exponent : ℤ => (RealFunctions.sec Z)^exponent)
      (show p = (p + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (RealFunctions.sec Z) (p + (-1)) 1 dom1)
  try simp only [power1_1]
  generalize (RealFunctions.sec Z)^(p + (-1)) = W1
  simp only [liftMN,joinMN]
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq Z
  generalize Real.sin Z = S at *
  generalize Real.cos Z = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy
  _root_.OSR.Rubi.rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.11 #19: rewriting as another integral. -/
theorem rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.conditions
      rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.body
      rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.result rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, rfl, ⟨hb, hn⟩, hp⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .sec (a + b * P.pow x k) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sec (a + b * P.pow x k)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k + 1) := hb5.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.cos (a + b * P.pow t k) ≠ 0 := fun h => h40 (by simp [tri.2.1, h])
  have hd := (Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 a b (P.pow t k) h0).comp t
    (K.hasDerivAt_pow_div hb2.self_of_nhds)
  refine ((((K.hasDerivAt_pow_div hb6.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => I.fn .sec (a + b * P.pow v k)) hb4.self_of_nhds hd)).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ ht, K.pow_eq_pow_mul_zpow (p := m) (-k) ht (by push_cast; ring)]
  generalize P.pow (I.fn .sec (a + b * P.pow t k)) p = W
  have h3 := zpow_ne_zero k ht
  simp only [K.pow_int, K.pow_one, tri.1, tri.2.1, tri.2.2.1, cot, zpow_neg] at *
  generalize t ^ k = T at *
  generalize hz : a + b * T = z at *
  field_simp
  ring

theorem rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_real : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined
    Toolkit.real_cot_eq_cos_mul_inv_sin

theorem rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_cot_eq_cos_mul_inv_sin

theorem rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_complex : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy_holds_complex : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy, rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy_holds_real : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy, rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy_holds_real_integer_exponents : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy, rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_real_integer_exponents
