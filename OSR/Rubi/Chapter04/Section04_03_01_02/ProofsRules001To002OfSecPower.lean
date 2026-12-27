module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Syntax
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.app2 .mul (.var "a") (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")))]
  independent := ["a", "b", "d", "e", "f", "m"]
  conditions := [.or (.int (.app2 .mul (.int 2) (.var "m"))) (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)),
    .ne (.app2 .mul (.var "f") (.var "m")) (.int 0)]
  priority := 18310
  description := "RUBI 4.3.1.2 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:1" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#1"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.body (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.integrals[0]!).2 (.var "a") (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  have idx0 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8
  have guard1 := hcs (rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.conditions[1]!) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate])
  norm_num [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8] at guard1

  have h0 := hF.self_of_nhds
  norm_num [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "d" * (RealFunctions.sec (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
  have power0_1 : (env "d" * (RealFunctions.sec (env "e" + (env "f" * t))))^m = (env "d" * (RealFunctions.sec (env "e" + (env "f" * t))))^(m + (-1)) * (env "d" * (RealFunctions.sec (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" * (RealFunctions.sec (env "e" + (env "f" * t))))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "d" * (RealFunctions.sec (env "e" + (env "f" * t)))) (m + (-1)) 1 dom0)
  try simp only [power0_1]
  generalize (env "d" * (RealFunctions.sec (env "e" + (env "f" * t))))^(m + (-1)) = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_03_01_02Version4_16Rule023SecPowerTimesSquareOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_01_02Rule023SecPowerTimesPowerOfLinearInTanSubstitution
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.1.2 #1: rewriting as another integral. -/
theorem rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.conditions
      rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.body
      rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.result rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨-, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  generalize P.pow (d * I.fn UnaryOperation.sec (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  field_simp
  clear hn1 hn2 hb20 hb2c tri hc0
  grind

theorem rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_real : rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_off_all_cuts : rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

theorem rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_complex : rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution.x rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution.conditions rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution.body rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution.result
      rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution.integrals rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have he : env "a" ^ 2 + env "b" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 0) rfl)).2.2
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have h0m : env "m" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.mul (.mul (.pow_int (z := 2 * jm - 2) K
      (.var (m := "a") (by decide) (by decide)) h0a (.add (.var (m := "m") (by decide) (by decide))
      (.mul (.int (-1)) (.int 2))) (by
          rw [hm]
          push_cast
          ring))
      (.var (m := "b") (by decide) (by decide))) (.var (m := "f") (by decide) (by decide)))
      (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ h0a) h0b) h0f)))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.tan u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.tan
      w) hφ0) ▸ K.base_ne_zero_of_pow_defined (m := "n") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨hcos, hcos, (env "a" + env "b" * I.tan u), (env "a"), 1, hr0, h0a, one_ne_zero, by rw
      [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, -2 * jm + 2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (-2 * jm + 2 : ℤ) = ((env "a") ^ (2 * jm - 2 : ℤ))⁻¹ * (env "a") ^ (0 : ℤ)
      from (by
          rw [hb, ← zpow_neg, ← zpow_add₀ h0a]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.tan u) (env "b" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.tan u) "x" = env "b" * I.tan u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.tan u := congrArg (fun w => env
      "b" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (env "a" + (((-1 : ℤ) : 𝕜) * (env "b" * I.tan u))) = N.monomial (-1) 2 (-2) 0 :=
      N.mon_of_mul ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination -I.tan u ^ 2 * he)
      hq
    have g2 : (env "a" + (env "b" * I.tan u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.tan w))) hφ).trans g2
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_left (.mul_power_left (m := "m") K vsec hm (.shift_exponent (m := "n") (z := jm - 1) K (.app2
      _ (S.var (by decide)) (.expression_to_variable (hT.trans hy.symm))) vg2 ⟨⟨trivial, ⟨trivial, ((ConstantValue.inv K
      (.int 2) (by norm_num)) _ (.update (x := "x") (N := "I1") _)).1⟩⟩, ⟨trivial, trivial⟩⟩ (show
      ((env "n" + (env "m" * P.pow (((2 : ℤ) : 𝕜)) ((-1 : ℤ) : 𝕜))) + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) :
      𝕜))) = env "n" + ((jm - 1 : ℤ) : 𝕜) from (by
          rw [hm]
          push_cast
          rw [K.pow_neg_one]
          ring))))
      (.pow K ⟨⟨trivial, ⟨trivial, trivial⟩⟩, g1⟩ (.add (.half K (S.hasIntegerValue_variable (m := "m") hm (by
      decide)) (jm) (by ring)) (.mul (.lit (-1)) (.lit 1))))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_02Rule002SecPowerTimesPowerOfLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction_holds_complex : rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction, rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0))) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction_holds_real : rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction, rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0))) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction_holds_real_integer_exponents : rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.var "m")) (.int 0))]
    (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction, rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0))) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_03_01_02Rule001SecPowerTimesLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_02Rule001SecPowerTimesLinearInTanReductionNondegenerate_holds_real_integer_exponents
