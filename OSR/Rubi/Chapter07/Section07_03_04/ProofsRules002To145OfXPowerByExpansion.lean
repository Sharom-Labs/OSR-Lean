module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules001To012WithPowersOfLinearInArccothOrArctanh
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules097To107WithPowersOfXAndQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules109To127WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules128To149WithLogarithmsAndGeneralForms
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.ReductionRules

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: rules that split into two integrals -/

namespace OSR.Rubi
section
open OSR OSR.Calculus

/-- `rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion` with RUBI's own conditions, for integer exponents. -/
def rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "d") (.var "f")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m")]
  priority := 6588
  description := "Rubi 7.3.4 cell 6 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#6", license := some "MIT"}]}

/-- `rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion` with RUBI's own conditions, for integer exponents. -/
def rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0)]
  priority := 6584
  description := "Rubi 7.3.4 cell 2 from the 4.17.3.0 release."
  provenance := {method := .derived, sources := [{name := "Rubi", revision := some Toolkit.rubiRepositoryRevision, locator := "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#2", license := some "MIT"}]}

end
end OSR.Rubi

namespace OSR.Rubi
section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- Definedness supplies the nonzero division parameters, including the scale
of a negative monomial. The square equality alone would allow zero slopes. -/
theorem rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.body rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.result rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.integrals
  intro env gs t source
  have gi := gs _ (show rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions[0]! ∈ rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions by simp [rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate])
  have gp := gs _ (show rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions[1]! ∈ rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions by simp [rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate])
  have ge := gs _ (show rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions[2]! ∈ rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions by simp [rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate])
  have gm := gs _ (show rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions[3]! ∈ rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions by simp [rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate])
  norm_num [rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp ge gm
  obtain ⟨p,hp⟩ := gi
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate, Defined, eval, FieldInterpretation.real,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  have negm : 0 < m := by exact_mod_cast (show 0 < (m:ℝ) by rwa [←em])
  have hM : intValue? (env "m" + -1) = some (m-1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast;ring)
  have atT := source.self_of_nhds
  norm_num [rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate, Defined,eval,FieldInterpretation.real,hp,hm] at atT
  have hc : env "c" ≠ 0 := by tauto
  have den : env "d"+env "e"*t ≠ 0 := by tauto
  have he : env "e" ≠ 0 := by
    intro ez
    have cz : (env "c" * env "d") ^ 2 = 0 := by rw [mul_pow]; simpa [ez] using ge
    have dz : env "d"=0 := by simpa [hc] using cz
    simp [dz,ez] at den
  have hd : env "d" ≠ 0 := by
    intro dz
    simp [dz,he] at ge
  
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;>
      norm_num [rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate,Defined,eval,FieldInterpretation.real,hm,hM,hp] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,he,hd]
  · have s₁ := slopes _ (show rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.integrals[0]! ∈ rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.integrals by simp [rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate])
    have s₂ := slopes _ (show rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.integrals[1]! ∈ rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.integrals by simp [rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate])
    norm_num [rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate,eval,assignmentWithIntegralValues,FieldInterpretation.real,hM,hm,hp] at s₁ s₂ ⊢
    apply ((s₁.const_mul (env "f"*(env "e")⁻¹)).add (s₂.const_mul (env "d"*env "f"*(env "e")⁻¹)).neg).congr_deriv
    have scale : (env "f"*t)^(m-1)*(env "f"*t)=(env "f"*t)^m := by
      by_cases z:env "f"*t=0
      · simp [z,zero_zpow _ (by omega : m≠0)]
      · rw [← zpow_add_one₀ z];congr 1;omega
    rw [←scale]
    field_simp [he,den]
    ring

/-- Definedness supplies the nonzero division parameters, including the scale
of a negative monomial. The square equality alone would allow zero slopes. -/
theorem rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.body rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.result rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.integrals
  intro env gs t source
  have gi := gs _ (show rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions[0]! ∈ rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions by simp [rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate])
  have gp := gs _ (show rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions[1]! ∈ rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions by simp [rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate])
  have ge := gs _ (show rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions[2]! ∈ rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions by simp [rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate])
  have gm := gs _ (show rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions[3]! ∈ rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.conditions by simp [rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate])
  norm_num [rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp ge gm
  obtain ⟨p,hp⟩ := gi
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate, Defined, eval, FieldInterpretation.real,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  have negm : m < -1 := by exact_mod_cast (show (m:ℝ) < -1 by rwa [←em])
  have hM : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast;ring)
  have atT := source.self_of_nhds
  norm_num [rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate, Defined,eval,FieldInterpretation.real,hp,hm] at atT
  have hc : env "c" ≠ 0 := by tauto
  have den : env "d"+env "e"*t ≠ 0 := by tauto
  have he : env "e" ≠ 0 := by
    intro ez
    have cz : (env "c" * env "d") ^ 2 = 0 := by rw [mul_pow]; simpa [ez] using ge
    have dz : env "d"=0 := by simpa [hc] using cz
    simp [dz,ez] at den
  have hd : env "d" ≠ 0 := by
    intro dz
    simp [dz,he] at ge
  have hf : env "f" ≠ 0 := by grind
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;>
      norm_num [rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate,Defined,eval,FieldInterpretation.real,hm,hM,hp] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,he,hd,hf]
  · have s₁ := slopes _ (show rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.integrals[0]! ∈ rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.integrals by simp [rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate])
    have s₂ := slopes _ (show rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.integrals[1]! ∈ rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate.integrals by simp [rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate])
    norm_num [rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansionNondegenerate,eval,assignmentWithIntegralValues,FieldInterpretation.real,hM,hm,hp] at s₁ s₂ ⊢
    apply ((s₁.const_mul ((env "d")⁻¹)).add (s₂.const_mul (env "e"*((env "f")⁻¹*(env "d")⁻¹))).neg).congr_deriv
    have scale : (env "f"*t)^(m+1)=(env "f"*t)^m*(env "f"*t) := zpow_add_one₀ (by simp;grind) _
    rw [scale]
    field_simp [hf,hd,den]
    ring_nf
    have nz : t*env "e"+env "d"≠0 := by simpa only [mul_comm,add_comm] using den
    field_simp [nz]
    ring

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion.conditions rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion.body
      rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion.result rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC, env "p" = p,
      env "d" = d, env "e" = e at *
  have H : P.powDefined (f * x) variableM := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hB : d + e * x ≠ 0 := by tauto
  simp only [L.powDefined_sub_one_iff, L.pow_sub_one h0]
  refine ⟨by tauto, by tauto, ?_⟩
  have hf := left_ne_zero_of_mul h0
  have hx := right_ne_zero_of_mul h0
  generalize P.pow (f * x) variableM = W at *
  generalize P.pow (a + b * I.fn .arctanh (variableC * x)⁻¹) p = V at *
  field_simp
  ring

theorem rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_real : rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion.HoldsForAllExponents .real := rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex : rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule002XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion.conditions rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion.body
      rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion.result rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC, env "p" = p,
      env "d" = d, env "e" = e at *
  have H : P.powDefined (f * x) variableM := by tauto
  have h0 := L.pow.ne_zero _ _ H
  have hB : d + e * x ≠ 0 := by tauto
  have hf := left_ne_zero_of_mul h0
  have hx := right_ne_zero_of_mul h0
  have hdf : d * f ≠ 0 := mul_ne_zero (by tauto) hf
  simp only [L.powDefined_add_one_iff, L.pow_add_one h0]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow (f * x) variableM = W at *
  generalize P.pow (a + b * I.fn .arctanh (variableC * x)⁻¹) p = V at *
  field_simp
  ring

theorem rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_real : rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion.HoldsForAllExponents .real := rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_complex : rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule006XPowerTimesPowerOfLinearInArccothOverLinearExpansion_holds_of_laws InterpretationLaws.complex

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.conditions rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.body
      rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.result rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = variableC, env "p" = p at *
  have H : P.powDefined x variableM := by tauto
  have hx := L.pow.ne_zero _ _ H
  have H' : P.powDefined (d + e * x ^ 2) q := by tauto
  have h0 := L.pow.ne_zero _ _ H'
  simp only [L.powDefined_add_one_iff, L.pow_add_one h0, L.powDefined_sub_ofNat_iff, L.pow_sub_ofNat hx]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x variableM = W at *
  generalize P.pow (d + e * x ^ 2) q = U at *
  generalize P.pow (a + b * I.fn .arctanh (variableC * x)⁻¹) p = V at *
  field_simp
  ring

theorem rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real : rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.HoldsForAllExponents .real := rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex : rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_of_laws InterpretationLaws.complex

/-- Two residuals eliminate or introduce a quadratic factor. -/
theorem rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real_integer_exponents : rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.conditions rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.body rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.result rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.integrals
  intro env gs t source
  have he := gs _ (show rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.conditions[0]! ∈ rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.conditions by simp [rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion])
  norm_num [rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,Condition.Holds] at he
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,hq] at hs
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,hq,hm] at hs
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,hq,hm,hp] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  have eq := (intValue?_eq_some_iff _ _).1 hq
  have q1 : intValue? (env "q"+1) = some (q+1) := (intValue?_eq_some_iff _ _).2 (by rw [eq]; push_cast; rfl)
  have m2 : intValue? (env "m"+(-2)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have reg (z:ℝ) (h : Defined FieldInterpretation.real (Function.update env "x" z) rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ (q < 0 → env "d"+env "e"*z^2 ≠ 0) := by
    norm_num [rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,hq,hm,hp,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at h
    grind
  obtain ⟨hc,ht,hQ⟩ := reg t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;> have hz := reg z h <;>
      norm_num [rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,hq,hp,hm,q1,m2,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,he,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two]
  · have s₁ := slopes _ (show rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.integrals[0]! ∈ rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.integrals by simp [rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion])
    have s₂ := slopes _ (show rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.integrals[1]! ∈ rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.integrals by simp [rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion])
    norm_num [rubi07_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hp,hq,q1,m2,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at s₁ s₂ ⊢
    apply ((s₁.const_mul (env "e")⁻¹).add (s₂.const_mul (env "d"*(env "e")⁻¹)).neg).congr_deriv
    have qstep : (env "d"+env "e"*t^2)^(q+1) = (env "d"+env "e"*t^2)^q*(env "d"+env "e"*t^2) := by
      by_cases hz : env "d"+env "e"*t^2 = 0
      · rw [hz, mul_zero, zero_zpow _ (by have := mt hQ (not_not.2 hz); omega)]
      · exact zpow_add_one₀ hz q
    have mstep : t^(m+(-2:ℤ) : ℤ)*t^2 = t^(m : ℤ) := by
      rw [← zpow_natCast t 2, ← zpow_add₀ ht]
      congr 1
      ring
    rw [qstep, ← mstep]
    field_simp [he]
    ring

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_real_integer_exponents : rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion.Holds .real := Toolkit.mul_linear_expansion_holds _ _ _

theorem rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_complex_integer_exponents : rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion.Holds .complex := Toolkit.mul_linear_expansion_holds _ _ _

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.conditions rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.body
      rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.result rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hc hF ⊢
  generalize env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = variableC, env "p" = p at *
  have H : P.powDefined x variableM := by tauto
  have hx := L.pow.ne_zero _ _ H
  have H' : P.powDefined (d + e * x ^ 2) q := by tauto
  have h0 := L.pow.ne_zero _ _ H'
  simp only [L.powDefined_add_one_iff, L.pow_add_one h0, L.powDefined_add_ofNat_iff, L.pow_add_ofNat hx]
  refine ⟨by tauto, by tauto, ?_⟩
  generalize P.pow x variableM = W at *
  generalize P.pow (d + e * x ^ 2) q = U at *
  generalize P.pow (a + b * I.fn .arctanh (variableC * x)⁻¹) p = V at *
  field_simp
  ring

theorem rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real : rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.HoldsForAllExponents .real := rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_complex : rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_of_laws InterpretationLaws.complex

/-- Two residuals eliminate or introduce a quadratic factor. -/
theorem rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion_holds_real_integer_exponents : rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.conditions rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.body rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.result rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.integrals
  intro env gs t source
  have hd := gs _ (show rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.conditions[0]! ∈ rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.conditions by simp [rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion])
  norm_num [rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,Condition.Holds] at hd
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,hq] at hs
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,hq,hm] at hs
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,hq,hm,hp] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  have eq := (intValue?_eq_some_iff _ _).1 hq
  have q1 : intValue? (env "q"+1) = some (q+1) := (intValue?_eq_some_iff _ _).2 (by rw [eq]; push_cast; rfl)
  have m2 : intValue? (env "m"+(2)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have reg (z:ℝ) (h : Defined FieldInterpretation.real (Function.update env "x" z) rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ (q < 0 → env "d"+env "e"*z^2 ≠ 0) := by
    norm_num [rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,hq,hm,hp,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at h
    grind
  obtain ⟨hc,ht,hQ⟩ := reg t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl <;> filter_upwards [source] with z h <;> have hz := reg z h <;>
      norm_num [rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,hq,hp,hm,q1,m2,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at h ⊢ <;> grind
  · filter_upwards with z
    norm_num [rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hd,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two]
  · have s₁ := slopes _ (show rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.integrals[0]! ∈ rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.integrals by simp [rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion])
    have s₂ := slopes _ (show rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.integrals[1]! ∈ rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion.integrals by simp [rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion])
    norm_num [rubi07_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothExpansion,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hp,hq,q1,m2,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_two] at s₁ s₂ ⊢
    apply ((s₁.const_mul (env "d")⁻¹).add (s₂.const_mul (env "e"*(env "d")⁻¹)).neg).congr_deriv
    have qstep : (env "d"+env "e"*t^2)^(q+1) = (env "d"+env "e"*t^2)^q*(env "d"+env "e"*t^2) := by
      by_cases hz : env "d"+env "e"*t^2 = 0
      · rw [hz, mul_zero, zero_zpow _ (by have := mt hQ (not_not.2 hz); omega)]
      · exact zpow_add_one₀ hz q
    have mstep : t^(m : ℤ)*t^2 = t^(m+2 : ℤ) := by
      rw [← zpow_natCast t 2, ← zpow_add₀ ht]
      congr 1
    rw [qstep, ← mstep]
    field_simp [hd]
    ring

theorem rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion.conditions rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion.body
      rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion.result rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "f" = f, env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = variableC at *
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_real : rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion.HoldsForAllExponents .real := rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_complex : rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccothExpansion_holds_of_laws InterpretationLaws.complex

end
end OSR.Rubi

namespace OSR.Rubi
section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion_holds_real_integer_exponents : rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion.conditions rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion.body rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion.result rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion.integrals
  intro env _ t source
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with z h
    all_goals norm_num [rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion,Defined,eval,FieldInterpretation.real] at h ⊢
    all_goals (repeat' apply And.intro) <;> first | tauto | (have b := h; grind)
  · apply Eventually.of_forall
    intro w
    norm_num [rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real]
  · have s₁ := slopes (rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion.integrals[0]!) (by simp [rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion])
    have s₂ := slopes (rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion.integrals[1]!) (by simp [rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion])
    have h := source.self_of_nhds
    norm_num [rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real] at s₁ s₂ h ⊢
    apply ((s₁.const_mul (1/2:ℝ)).add (s₂.const_mul (1/2:ℝ)).neg).congr_deriv
    rw [Toolkit.artanh_eq_half_log_difference _ (by tauto) (by tauto)]
    ring

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion_holds_real_integer_exponents : rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion.Holds .real := Toolkit.mul_linear_mul_expansion_holds _ _ _ _

theorem rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion_holds_complex_integer_exponents : rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion.Holds .complex := Toolkit.mul_linear_mul_expansion_holds _ _ _ _

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion.conditions rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion.body
      rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion.result rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "d" = d, env "m" = variableM, env "a" = a, env "b" = b, env "c" = variableC, env "n" = n at *
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion_holds_real : rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion.HoldsForAllExponents .real := rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion_holds_complex : rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule145LogOfXPowerTimesLinearInArccothOfXPowerOverXExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : InverseFunctionValueLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion.conditions rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion.body
      rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion.result rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, one_mul, neg_mul,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero,
    one_ne_zero, neg_eq_zero] at hF ⊢
  generalize env "d" = d, env "m" = variableM, env "c" = variableC, env "n" = n at *
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4⟩ := hF
  obtain ⟨h1, h2, h3⟩ := V.arctanh_ln _ (by tauto)
  refine ⟨by tauto, ?_⟩
  rw [h3]
  ring

theorem rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion_holds_real : rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion.HoldsForAllExponents .real := rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion_holds_of_laws InterpretationLaws.real InverseFunctionValueLaws.real

theorem rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion_holds_complex : rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule143LogOfXPowerTimesArccothOfXPowerOverXExpansion_holds_of_laws InterpretationLaws.complex InverseFunctionValueLaws.complex

end
end OSR.Rubi
