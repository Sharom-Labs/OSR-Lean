module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules001To019WithPowersOfCsc
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules020To033OfLinearInCsc
import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules034To046WithPowersOfLinearInCsc
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))),
    ("I2", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))))]
  independent := ["a", "b", "A", "B", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13754
  description := "RUBI 4.5.3.1 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):12" "4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec).m#12"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.conditions rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.body
    rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.result rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, RealFunctions.csc] at h
  have emp1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have ho0 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.body →
      (m < 0 → env "a" + env "b" * (Real.sin (env "e" + env "f" * w))⁻¹ ≠ 0) ∧
          Real.sin (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, RealFunctions.csc] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkm, emp1, RealFunctions.csc] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((Real.sin (env "e" + env "f" * t))⁻¹ *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkm, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((Real.sin (env "e" + env "f" * t))⁻¹ *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, emp1, RealFunctions.csc, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.result) = fun w => (env "A" * env "b" - env "a" * env "B") *
            (env "b")⁻¹ * Φ "I1" w + env "B" * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.body =
        (Real.sin (env "e" + env "f" * t))⁻¹ *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m *
        (env "A" + env "B" * (Real.sin (env "e" + env "f" * t))⁻¹) := by
      simp [rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate, eval, FieldInterpretation.real, hkm, RealFunctions.csc]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨hA0, hs0⟩ := hD t hF.self_of_nhds
    have eX0 : (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m + 1) =
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ (m) *
        (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" *
          (Real.sin (env "e" + env "f" *
          t))⁻¹) (m) 1 ((by by_cases hm : m < 0; exacts [Or.inl (hA0 hm), Or.inr (by omega)]))
      rwa [show m + ((1 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
    rw [eX0]
    rw [pow_one]
    generalize (env "a" + env "b" * (Real.sin (env "e" + env "f" * t))⁻¹) ^ m = G0
    generalize (Real.sin (env "e" + env "f" * t))⁻¹ = G1
    field_simp
    ring

end

section
open OSR OSR.Calculus

/-- `rubi4531r13` with the condition `f ≠ 0`. -/
def rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction with
    id := rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))) (.var "m")] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.3.1 #13: raising `m` by 1. -/
theorem rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate.conditions
      rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate.body
        rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate.result
      rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate, rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, he1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬2 * m + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : 2 * m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real : rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_complex : rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts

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
/-- 4.5.3.1 #12: splitting into two integrals. -/
theorem rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.conditions
      rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.body
      rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.result rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate_holds_real : rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate_holds_off_all_cuts : rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate_holds_complex : rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate_holds_off_all_cuts

end

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansion_holds_complex : rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansion, rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansion_holds_real : rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansion, rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansion, rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction_holds_complex : rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction_holds_real : rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction, rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_03_01Rule013CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real
