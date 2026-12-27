module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter09.Section09_03.StatedRules056To058
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Toolkit.EulerSubstitutions
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: Euler's substitutions for a function of `x` and `√(a + b x + c x²)` -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type}

theorem rubi09_03Rule056FunctionSubstitution_holds_of_laws [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : QuadraticRadicandNonzeroLaw I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule056FunctionSubstitution.conditions (undefinedAtZerosOf rubi09_03Rule056FunctionSubstitution.body [.var "x"]) rubi09_03Rule056FunctionSubstitution.result
      rubi09_03Rule056FunctionSubstitution.integrals rubi09_03Rule056FunctionSubstitution.substs := by
  refine L.substitutionHolds_of_hasStrictDerivAt_ne_zero fun env hc => ⟨2, fun x => (-1 * I.root (env "a") 2 + I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2) * x⁻¹,
    fun v => by simp [exprValue], fun x hF => ?_⟩
  have hG := hF.mono fun v hv => (definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv)
  replace hG := hG.mono fun v hv => And.intro ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv.1) hv.2
  have hF0 : exprValue I P (Function.update env "x" x) (undefinedAtZerosOf rubi09_03Rule056FunctionSubstitution.body [.var "x"]) =
      exprValue I P (Function.update env "x" x) rubi09_03Rule056FunctionSubstitution.body := by
    rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_excludedExpressionsNonzero, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  rw [hF0]
  simp only [rubi09_03Rule056FunctionSubstitution, L.pow.pow_two, L.pow.pow_neg_one, L.pow_two_defined, L.pow_neg_one_defined, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hG ⊢
  have hr : ∀ᶠ v in 𝓝 x, I.rootDefined (env "a" + env "b" * v + env "c" * v ^ 2) 2 := hG.mono fun v hv => by tauto
  have hf : I.ext.fnDefined "f" [x, I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2] := by
    have := hG.self_of_nhds; tauto
  have hr0 := hr.self_of_nhds
  have x0 : x ≠ 0 := by
    have := hG.self_of_nhds
    simpa [evalWithPowers] using (this.2 _ rfl).2
  have hd : env "b" ^ 2 - 4 * env "a" * env "c" ≠ 0 := by
    have := hc.1
    contrapose! this
    linear_combination this
  have ha := L.root_sq (env "a") (by tauto)
  obtain ⟨r1, r2, r3⟩ := hasStrictDerivAt_root_quadratic L Q hd hr
  have r4 := (r3.const_add (-1 * I.root (env "a") 2)).mul (hasStrictDerivAt_inv x0)
  generalize I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2 = R at *
  generalize hy : (-1 * I.root (env "a") 2 + R) * x⁻¹ = y at *
  obtain ⟨w0, ix, iR, i1⟩ := euler_substitution_of_sqrt_constant_coefficient hd ha r1 r2 x0 hy.symm
  have w2 : (env "c" + -1 * y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 w0
  refine ⟨_, by tauto, r4, ?_, ?_, ?_⟩
  · intro h
    rw [h] at i1
    simp at i1
  · rw [ix, iR]
    tauto
  · rw [ix, iR]
    have i3 : (env "c" * I.root (env "a") 2 + -1 * (env "b" * y) + I.root (env "a") 2 * y ^ 2) * ((env "c" + -1 * y ^ 2) ^ 2)⁻¹ = R * (env "c" + -1 * y ^ 2)⁻¹ := by
      rw [← iR, ← inv_pow]
      ring
    generalize I.ext.fn "f" [x, R] = T
    linear_combination (-(2 * T * ((env "b" + 2 * env "c" * x) * (2 * R)⁻¹ * x⁻¹ + (-1 * I.root (env "a") 2 + R) * -(x ^ 2)⁻¹))) * i3 - T * i1

theorem rubi09_03Rule057FunctionSubstitution_holds_of_laws [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : QuadraticRadicandNonzeroLaw I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule057FunctionSubstitution.conditions rubi09_03Rule057FunctionSubstitution.body rubi09_03Rule057FunctionSubstitution.result
      rubi09_03Rule057FunctionSubstitution.integrals rubi09_03Rule057FunctionSubstitution.substs := by
  refine L.substitutionHolds_of_hasStrictDerivAt_ne_zero fun env hc => ⟨2, fun x => I.root (env "c") 2 * x + I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2,
    fun v => by simp [exprValue], fun x hF => ?_⟩
  have hG := hF
  simp only [rubi09_03Rule057FunctionSubstitution, L.pow.pow_two, L.pow.pow_neg_one, L.pow_two_defined, L.pow_neg_one_defined, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hG ⊢
  have hr : ∀ᶠ v in 𝓝 x, I.rootDefined (env "a" + env "b" * v + env "c" * v ^ 2) 2 := hG.mono fun v hv => by tauto
  have hf : I.ext.fnDefined "f" [x, I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2] := by
    have := hG.self_of_nhds; tauto
  have hr0 := hr.self_of_nhds
  have hd : env "b" ^ 2 - 4 * env "a" * env "c" ≠ 0 := by
    have := hc.1
    contrapose! this
    linear_combination this
  have ha := L.root_sq (env "c") (by tauto)
  obtain ⟨r1, r2, r3⟩ := hasStrictDerivAt_root_quadratic L Q hd hr
  have r4 := ((hasStrictDerivAt_id x).const_mul (I.root (env "c") 2)).add r3
  rw [mul_one] at r4
  generalize I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2 = R at *
  generalize hy : I.root (env "c") 2 * x + R = y at *
  obtain ⟨w0, ix, iR, i1⟩ := euler_substitution_of_sqrt_leading_coefficient hd ha r1 r2 hy.symm
  have w2 : (env "b" + 2 * I.root (env "c") 2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 w0
  refine ⟨_, by tauto, r4, ?_, ?_, ?_⟩
  · intro h
    rw [h] at i1
    simp at i1
  · rw [ix, iR]
    tauto
  · rw [ix, iR]
    have i3 : (env "a" * I.root (env "c") 2 + env "b" * y + I.root (env "c") 2 * y ^ 2) * ((env "b" + 2 * I.root (env "c") 2 * y) ^ 2)⁻¹ = R * (env "b" + 2 * I.root (env "c") 2 * y)⁻¹ := by
      rw [← iR, ← inv_pow]
      ring
    generalize I.ext.fn "f" [x, R] = T
    linear_combination (-(2 * T * (I.root (env "c") 2 + (env "b" + 2 * env "c" * x) * (2 * R)⁻¹))) * i3 - T * i1

theorem rubi09_03Rule058FunctionSubstitution_holds_of_laws [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : QuadraticRadicandNonzeroLaw I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule058FunctionSubstitution.conditions rubi09_03Rule058FunctionSubstitution.body rubi09_03Rule058FunctionSubstitution.result
      rubi09_03Rule058FunctionSubstitution.integrals rubi09_03Rule058FunctionSubstitution.substs := by
  refine L.substitutionHolds_of_hasStrictDerivAt_ne_zero fun env hc => ⟨2, fun x => 2 * env "c" * I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2 * (env "b" + -1 * I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 + 2 * env "c" * x)⁻¹,
    fun v => by simp [exprValue], fun x hF => ?_⟩
  have hG := hF
  simp only [rubi09_03Rule058FunctionSubstitution, L.pow.pow_two, L.pow.pow_neg_one, L.pow_two_defined, L.pow_neg_one_defined, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hG ⊢
  have hr : ∀ᶠ v in 𝓝 x, I.rootDefined (env "a" + env "b" * v + env "c" * v ^ 2) 2 := hG.mono fun v hv => by tauto
  have hf : I.ext.fnDefined "f" [x, I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2] := by
    have := hG.self_of_nhds; tauto
  have hr0 := hr.self_of_nhds
  have hD : I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 ≠ 0 := by tauto
  have hc0 : env "c" ≠ 0 := by tauto
  have hs := L.root_sq (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) (by tauto)
  have hd : env "b" ^ 2 - 4 * env "a" * env "c" ≠ 0 := by
    have := pow_ne_zero 2 hD
    contrapose! this
    linear_combination hs + this
  obtain ⟨r1, r2, r3⟩ := hasStrictDerivAt_root_quadratic L Q hd hr
  have p0 := (euler_substitution_of_sqrt_discriminant hD hs hc0 r1 r2 rfl).1
  have r4 := (r3.const_mul (2 * env "c")).mul
    (hasStrictDerivAt_affine_inv p0)
  replace r4 := r4.congr_deriv (show _ = 2 * env "c" * ((env "b" + 2 * env "c" * x) * (2 * I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2)⁻¹) *
      (env "b" + -1 * I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 + 2 * env "c" * x)⁻¹ + 2 * env "c" * I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2 *
        (-(2 * env "c") * ((env "b" + -1 * I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 + 2 * env "c" * x) ^ 2)⁻¹) by ring)
  generalize I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2 = R at *
  generalize hy : 2 * env "c" * R * (env "b" + -1 * I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 + 2 * env "c" * x)⁻¹ = y at *
  obtain ⟨-, w0, ix, iR, i1⟩ := euler_substitution_of_sqrt_discriminant hD hs hc0 r1 r2 hy.symm
  have w3 := mul_ne_zero (mul_ne_zero two_ne_zero hc0) w0
  have w2 : (env "c" + -1 * y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 w0
  refine ⟨_, by tauto, r4, ?_, ?_, ?_⟩
  · intro h
    rw [h] at i1
    simp at i1
  · rw [ix, iR]
    tauto
  · rw [ix, iR]
    have i3 : (-1 * I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 * y) * ((env "c" + -1 * y ^ 2) ^ 2)⁻¹ = R * (env "c" + -1 * y ^ 2)⁻¹ := by
      rw [← iR, ← inv_pow]
      ring
    generalize I.ext.fn "f" [x, R] = T
    linear_combination (-(2 * T * (2 * env "c" * ((env "b" + 2 * env "c" * x) * (2 * R)⁻¹) * (env "b" + -1 * I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 + 2 * env "c" * x)⁻¹ + 2 * env "c" * R * (-(2 * env "c") * ((env "b" + -1 * I.root (env "b" ^ 2 + -1 * (4 * env "a" * env "c")) 2 + 2 * env "c" * x) ^ 2)⁻¹)))) * i3 - T * i1

theorem rubi09_03Rule056FunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule056FunctionSubstitution.heads rubi09_03Rule056FunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule056FunctionSubstitution.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi09_03Rule056FunctionSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E)⟩⟩

theorem rubi09_03Rule056FunctionSubstitution_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_03Rule056FunctionSubstitution.heads rubi09_03Rule056FunctionSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule056FunctionSubstitution.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi09_03Rule056FunctionSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E)⟩⟩

open OSR.Calculus in
/-- `rubi09_03Rule056FunctionSubstitution`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi09_03Rule056FunctionSubstitutionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi09_03Rule056FunctionSubstitution.withConstantsOffCut with id := "integration.rubi09_03Rule056FunctionSubstitutionWithConstantsOffCut" }

/-- The heads of `rubi09_03Rule056FunctionSubstitutionWithConstantsOffCut`. -/
noncomputable def rubi09_03Rule056FunctionSubstitutionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi09_03Rule056FunctionSubstitution.heads

theorem rubi09_03Rule056FunctionSubstitutionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi09_03Rule056FunctionSubstitutionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi09_03Rule056FunctionSubstitutionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi09_03Rule056FunctionSubstitution.heads]) rubi09_03Rule056FunctionSubstitution_holds_off_all_cuts

theorem rubi09_03Rule057FunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule057FunctionSubstitution.heads rubi09_03Rule057FunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule057FunctionSubstitution.heads], fun E _ =>
    rubi09_03Rule057FunctionSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E)⟩

theorem rubi09_03Rule057FunctionSubstitution_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_03Rule057FunctionSubstitution.heads rubi09_03Rule057FunctionSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule057FunctionSubstitution.heads], fun E _ =>
    rubi09_03Rule057FunctionSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi09_03Rule057FunctionSubstitution`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi09_03Rule057FunctionSubstitutionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi09_03Rule057FunctionSubstitution.withConstantsOffCut with id := "integration.rubi09_03Rule057FunctionSubstitutionWithConstantsOffCut" }

/-- The heads of `rubi09_03Rule057FunctionSubstitutionWithConstantsOffCut`. -/
noncomputable def rubi09_03Rule057FunctionSubstitutionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi09_03Rule057FunctionSubstitution.heads

theorem rubi09_03Rule057FunctionSubstitutionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi09_03Rule057FunctionSubstitutionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi09_03Rule057FunctionSubstitutionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi09_03Rule057FunctionSubstitution.heads]) rubi09_03Rule057FunctionSubstitution_holds_off_all_cuts

theorem rubi09_03Rule058FunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule058FunctionSubstitution.heads rubi09_03Rule058FunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule058FunctionSubstitution.heads], fun E _ =>
    rubi09_03Rule058FunctionSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E)⟩

theorem rubi09_03Rule058FunctionSubstitution_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_03Rule058FunctionSubstitution.heads rubi09_03Rule058FunctionSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule058FunctionSubstitution.heads], fun E _ =>
    rubi09_03Rule058FunctionSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E)⟩

open OSR.Calculus in
/-- `rubi09_03Rule058FunctionSubstitution`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi09_03Rule058FunctionSubstitutionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi09_03Rule058FunctionSubstitution.withConstantsOffCut with id := "integration.rubi09_03Rule058FunctionSubstitutionWithConstantsOffCut" }

/-- The heads of `rubi09_03Rule058FunctionSubstitutionWithConstantsOffCut`. -/
noncomputable def rubi09_03Rule058FunctionSubstitutionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi09_03Rule058FunctionSubstitution.heads

theorem rubi09_03Rule058FunctionSubstitutionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi09_03Rule058FunctionSubstitutionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi09_03Rule058FunctionSubstitutionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi09_03Rule058FunctionSubstitution.heads]) rubi09_03Rule058FunctionSubstitution_holds_off_all_cuts

end

end OSR.Rubi
