module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules001To002WithPowersOfCosAndLinearInSin
public import OSR.Rubi.Chapter04.Section04_03_11.StatedRules001To024
public import OSR.Rubi.Chapter04.Section04_05_11.StatedRules001To018
public import OSR.Toolkit.Sine
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Syntax
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/4 else if s = "f" then 0 else if s = "a" then 2 else if s = "p" then -1 else if s = "n" then 0 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansion, rubi04_01_02_02Rule002CosPowerTimesSinPowerTimesLinearInSinExpansionNondegenerate, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]

theorem rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]

theorem rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

theorem rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RealRuleAppliesAtWithNonzeroIntegrand rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "a" then 2 else 1
  refine ⟨env,1,?_,Eventually.of_forall fun v => ?_,?_⟩ <;> norm_num [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution, env, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four, Real.tan_pi_div_four]
  all_goals positivity

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "b") (.var "g")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "e", "f", "g", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.var "g")) (.int 0)]
  priority := 12898
  description := "RUBI 4.1.1.3 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m:1" "4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m.m#1"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real := by
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.body (rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.integrals[0]!).2 (rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.integrals[1]!).2 (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "b") (.var "g")) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have idx0 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)

  have guard0 := hcs (rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate])
  norm_num [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard0
  have guard1 := hcs (rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate])
  norm_num [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard1
  have guard2 := hcs (rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate])
  norm_num [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at guard2
  have intGuard1 : (p : ℤ) ≠ -1 := by exact_mod_cast guard1
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7] at h0
  repeat' casesm* _ ∧ _
  have a_nonzero : env "a" ≠ 0 := by
    intro ha
    rw [ha] at guard0
    simp at guard0
    grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "g" * (Real.tan (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ p := by nextDom
  have power0_1 : (env "g" * (Real.tan (env "e" + (env "f" * t))))^(p + (1)) = (env "g" * (Real.tan (env "e" + (env "f" * t))))^p * (env "g" * (Real.tan (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "g" * (Real.tan (env "e" + (env "f" * t))))^exponent)
      (show (p + (1)) = p+(1:ℕ) by omega)).trans (zpow_add_int (env "g" * (Real.tan (env "e" + (env "f" * t)))) p 1 dom0)
  try simp only [power0_1]
  generalize (env "g" * (Real.tan (env "e" + (env "f" * t))))^p = W0
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.3 #1: splitting into two integrals. -/
theorem rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.conditions
      rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.body
      rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.result rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨he1, hn1, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬a = 0 := by grind
  have hb9 : ∀ᶠ x in 𝓝 t, I.fnDefined .sec (e + f * x) := hb2.mono fun x h =>
    tri.2.2.2.1 _ fun h' => K.ne_zero _ _ h (by simp [tri.1, h'])
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine ((h1.const_mul _).add ((h2.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (g * I.tan (e + f * t)) p = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz3
    clear hn1 hn2 hn3 hg1 hb20 hb30 hb2c tri hc0 hs0
    grind
  · field_simp
    subst hz3
    clear hn1 hn2 hn3 hg1 hb20 hb30 hb2c tri hc0 hs0
    grind

theorem rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real : rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_off_all_cuts : rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients

theorem rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_complex : rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution.x rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution.conditions rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution.body rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution.result
      rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution.integrals rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have he : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 0) rfl)).2.2
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jp, hp⟩ := exists_eq_two_mul_sub_one_of_half_succ_int K (m := "p") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.var (m := "f") (by decide) (by decide))
      h0f))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq _ ▸ fr.ne_zero_of_trig_pow_occurs K (o₂ := .tan) (G :=
      I.tan) (fun _ _ => rfl) "p" (by decide) hF)
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.sin u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.sin
      w) hφ0) ▸ K.base_ne_zero_of_pow_defined (m := "m") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨trivial, hcos, (env "a" + env "b" * I.sin u), (env "b"), I.sin u, hr0, h0b, hsin, rfl,
      fun N ha hb hc' ht hφ => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.sin u) (env "b" * I.sin u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.sin u) "x" = env "b" * I.sin u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.sin u := congrArg (fun w => env
      "b" * I.sin w) hφ
    have fx : Function.update env "x" (env "b" * I.sin u) "x" = N.monomial 0 1 0 1 :=
      (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb, ht, mul_comm])
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have g1 : (env "a" + (((-1 : ℤ) : 𝕜) * (env "b" * I.sin u))) = N.monomial (-1) 2 2 0 := N.mon_of_mul
      ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination he)
      hq
    have g2 : (env "a" + (env "b" * I.sin u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.sin w))) hφ).trans g2
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 1 := (congrArg I.tan hφ).trans (by
          rw [A.tan_eq]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "p") K vtan hp (.shift_exponent (m := "m") (z := -jp) K
      (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans hy.symm))) vg2 ⟨trivial, ⟨⟨trivial, ⟨trivial,
      trivial⟩⟩, ((ConstantValue.inv K (.int 2) (by norm_num)) _ (.update (x := "x") (N := "I1") _)).1⟩⟩
      (show (env "m" + ((((-1 : ℤ) : 𝕜) * (env "p" + ((1 : ℤ) : 𝕜))) * P.pow (((2 : ℤ) : 𝕜)) ((-1 :
      ℤ) : 𝕜))) = env "m" + ((-jp : ℤ) : 𝕜) from (by
          rw [hp]
          push_cast
          rw [K.pow_neg_one]
          ring))))
      (.pow K (.var fx) (S.hasIntegerValue_variable (m := "p") hp (by decide)))) (.pow K (.pow K ⟨⟨trivial, ⟨trivial,
      trivial⟩⟩, g1⟩ (.half K (.add (S.hasIntegerValue_variable (m := "p") hp (by decide)) (.lit 1)) (jp) (by ring)))
      (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution .real :=
  rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule002TanPowerTimesPowerOfLinearInSinSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy_holds_complex : rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "g")) (.int 0))]
    (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy, rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy_holds_real : rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "g")) (.int 0))]
    (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy, rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy_holds_real_integer_exponents : rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "g")) (.int 0))]
    (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy, rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents
