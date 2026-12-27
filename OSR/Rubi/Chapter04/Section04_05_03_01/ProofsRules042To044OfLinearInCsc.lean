module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules034To046WithPowersOfLinearInCsc
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules001To019WithPowersOfCsc
import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules020To033OfLinearInCsc
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Secant
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TwoIntegralExpansion
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus
set_option maxHeartbeats 170000

theorem rubi04_05_03_01Rule042SqrtOfLinearInCscTimesLinearInCscOverSqrtCscExpansion_holds_real_integer_exponents : rubi04_05_03_01Rule042SqrtOfLinearInCscTimesLinearInCscOverSqrtCscExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_05_03_01Rule042SqrtOfLinearInCscTimesLinearInCscOverSqrtCscExpansion.body (rubi04_05_03_01Rule042SqrtOfLinearInCscTimesLinearInCscOverSqrtCscExpansion.integrals[0]!).2 (rubi04_05_03_01Rule042SqrtOfLinearInCscTimesLinearInCscOverSqrtCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_03_01Rule042SqrtOfLinearInCscTimesLinearInCscOverSqrtCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_03_01Rule042SqrtOfLinearInCscTimesLinearInCscOverSqrtCscExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_05_03_01Rule042SqrtOfLinearInCscTimesLinearInCscOverSqrtCscExpansion.conditions[0]! ∈ rubi04_05_03_01Rule042SqrtOfLinearInCscTimesLinearInCscOverSqrtCscExpansion.conditions by simp [rubi04_05_03_01Rule042SqrtOfLinearInCscTimesLinearInCscOverSqrtCscExpansion])
  have g1 := guards _ (show rubi04_05_03_01Rule042SqrtOfLinearInCscTimesLinearInCscOverSqrtCscExpansion.conditions[1]! ∈ rubi04_05_03_01Rule042SqrtOfLinearInCscTimesLinearInCscOverSqrtCscExpansion.conditions by simp [rubi04_05_03_01Rule042SqrtOfLinearInCscTimesLinearInCscOverSqrtCscExpansion])
  clear guards
  norm_num [rubi04_05_03_01Rule042SqrtOfLinearInCscTimesLinearInCscOverSqrtCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at g0 g1 hw ⊢
  generalize Real.sin (env "e" + env "f" * w) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "A" = A at *
  generalize env "B" = B at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "d" = d at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (d * s) ^ 2 = d * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (d * s) = u at *
  generalize Real.sqrt (a + b * s) = v at *
  have hd : d ≠ 0 := by
    intro hz
    subst d
    simp_all
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.pow (.app2 .mul (.var "a") (.var "d")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "A", "B", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.app2 .mul (.var "a") (.var "d")) (.int 0)]
  priority := 13511
  description := "RUBI 4.5.3.1 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):43" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#43"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.conditions rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.body
    rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.result rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.integrals
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have had : env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "a") (.var "d")) (.int 0)) (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkk, RealFunctions.csc] at h
  have hd : env "d" ≠ 0 := right_ne_zero_of_mul had
  have enp1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have ho0 : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.body →
      (k < 0 → env "d" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) ∧
          Real.sin (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0 := by
    intro w h
    simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkk, enp1, Toolkit.intValue_real_neg_one, RealFunctions.csc] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, ha, hd]
  · simp only [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkk, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (k + 1) *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, enp1, Toolkit.intValue_real_neg_one, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.result) = fun w => env "A" * (env "a")⁻¹ * Φ "I1" w +
            -((env "A" * env "b" - env "a" * env "B") * (env "a" * env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.body =
        (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ k *
        (env "A" + env "B" * (Real.sin (env "e" + env "f" * t))⁻¹) *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹)⁻¹ := by
      simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate, eval, FieldInterpretation.real, hkk, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hS0, hs0, hA0⟩ := hD t hF.self_of_nhds
    have eX0 : (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (k + 1) =
        (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (k) *
        (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "d" *
          (Real.sin (env "e" + env "f" *
          t))⁻¹) (k) 1 ((by by_cases hk : k < 0; exacts [Or.inl (hS0 hk), Or.inr (by omega)]))
      rwa [show k + ((1 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
    rw [eX0]
    rw [pow_one]
    generalize (env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ k = G0
    generalize (Real.sin (env "e" + env "f" * t))⁻¹ = Y at hA0 ⊢
    generalize hE : env "a" + env "b" * Y = Dz at hA0 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.3.1 #44: rewriting as the same integral. -/
theorem rubi04_05_03_01Rule044PowerOfLinearInCscTimesCscPowerTimesLinearInCscUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule044PowerOfLinearInCscTimesCscPowerTimesLinearInCscUnevaluated.conditions
      rubi04_05_03_01Rule044PowerOfLinearInCscTimesCscPowerTimesLinearInCscUnevaluated.body rubi04_05_03_01Rule044PowerOfLinearInCscTimesCscPowerTimesLinearInCscUnevaluated.result
      rubi04_05_03_01Rule044PowerOfLinearInCscTimesCscPowerTimesLinearInCscUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule044PowerOfLinearInCscTimesCscPowerTimesLinearInCscUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_05_03_01Rule044PowerOfLinearInCscTimesCscPowerTimesLinearInCscUnevaluated_holds_real : rubi04_05_03_01Rule044PowerOfLinearInCscTimesCscPowerTimesLinearInCscUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule044PowerOfLinearInCscTimesCscPowerTimesLinearInCscUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_03_01Rule044PowerOfLinearInCscTimesCscPowerTimesLinearInCscUnevaluated_holds_complex : rubi04_05_03_01Rule044PowerOfLinearInCscTimesCscPowerTimesLinearInCscUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule044PowerOfLinearInCscTimesCscPowerTimesLinearInCscUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansion
  _root_.OSR.Rubi.rubi04_05_03_01Rule027PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm
  _root_.OSR.Rubi.rubi04_05_03_01Rule015CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule006CscTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule002TwoFactorsOfLinearInCscTimesCscPowerReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.3.1 #43: splitting into two integrals. -/
theorem rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.conditions
      rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.body
      rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.result rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb5.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : d * cn = z2 at *
  generalize hz5 : a + b * cn = z5 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz5
  clear hn1 hn2 hn3 hn4 hb20 hb50
  grind

theorem rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate_holds_real : rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate_holds_off_all_cuts : rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate_holds_complex : rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy_holds_complex : rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy, rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0)) (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy_holds_real : rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy, rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0)) (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy_holds_real_integer_exponents : rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "a") (.var "d")) (.int 0))]
    (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy, rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0)) (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopyNondegenerate_holds_real_integer_exponents
