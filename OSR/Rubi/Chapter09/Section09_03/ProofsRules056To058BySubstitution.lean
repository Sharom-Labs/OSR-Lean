module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter09.Section09_03.StatedRules056To058
public import OSR.Toolkit.ReductionFormula
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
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

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem principal_euler_substitution {I : FieldInterpretation ℂ} {P : PowerExtension I}
    {r : CalculusRule} {F H g : Expr} {D : (String → ℂ) → Expr → Prop} {C : (String → ℂ) → Condition → Prop}
    (hx : r.x = "x") (hs : r.shape = .antiderivSubst) (hI : r.integrals = [("I1", H)])
    (hg : r.substs = [("I1", g)])
    (hresult : ∀ η, D η r.result)
    (hval : ∀ η, evalWithPowers I P η r.result = 2 * η "I1")
    (h : ∀ env, (∀ c ∈ r.conditions, C env c) → ∃ y : ℂ → ℂ,
      (∀ v, evalWithPowers I P (Function.update env "x" v) g = y v) ∧
      ∀ t, (∀ᶠ v in 𝓝 t, D (Function.update env "x" v) F) → ∃ d,
        D (Function.update env "x" t) g ∧ HasStrictDerivAt y d t ∧ d ≠ 0 ∧
        D (Function.update env "x" (y t)) H ∧
        evalWithPowers I P (Function.update env "x" t) F = 2 * (evalWithPowers I P (Function.update env "x" (y t)) H * d)) :
    r.HoldsOnDomain I P D C F := by
  simp only [CalculusRule.HoldsOnDomain, hs, hx, hI, hg]
  intro env hc t hF
  obtain ⟨y, hy, h⟩ := h env hc
  have hat : ∀ v, substitutedValueAtWithPowers I P env [("I1", g)] "x" "I1" v = y v := fun v => by
    simp [substitutedValueAtWithPowers, hy]
  have h₁ := hF.eventually_nhds.mono fun v hv => h v hv
  obtain ⟨d, hcoord, hd, hd0, hfund, hderiv⟩ := h t hF
  refine ⟨?_, fun Φ hΦ => ⟨Eventually.of_forall fun _ => hresult _, ?_⟩⟩
  · intro i hi
    obtain rfl : i = ("I1", H) := by simpa using hi
    refine ⟨h₁.mono fun v hv j hj => ?_, ?_⟩
    · obtain rfl : g = j := by simpa using hj
      exact hv.choose_spec.1
    · rw [hat, ← hd.map_nhds_eq hd0]
      exact h₁.mono fun v hv => hv.choose_spec.2.2.2.1
  · have hp := hΦ ("I1", H) (by simp)
    simp only [hat] at hp
    have hd' := (hp.comp t hd.hasDerivAt).const_mul (2 : ℂ)
    rw [← hderiv] at hd'
    convert hd' using 1
    ext v
    rw [hval]
    simp [assignmentWithSubstitutedIntegralValuesWithPowers, hat]

private theorem two_int_domain (z : ℂ) : ∃ n : ℤ, (2 : ℂ) = ↑n ∧ (n < 0 → z ≠ 0) :=
  ⟨2, by norm_num⟩

local macro "euler_principal" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [$ts,*, two_int_domain, HasValueOffCuts, ConditionHoldsWithPrincipalValues, PrincipalDomain.complex,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.args, Expr.closed,
    Function.update, evalWithPowers, evalArgumentsWithPowers, ArgumentsHaveValuesOffCuts, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_neg_one, Complex.cpow_ofNat, div_eq_mul_inv,
    intValue?_eq_some_iff, undefinedAtZerosOf, undefinedOnBranchCutsOf] $[$loc]?)

theorem rubi09_03Rule056FunctionSubstitution_holds_complex :
    rubi09_03Rule056FunctionSubstitution.HoldsForAllExponentsWithHeads rubi09_03Rule056FunctionSubstitution.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule056FunctionSubstitution.heads], fun E _ => ?_⟩
  refine ⟨by simp [rubi09_03Rule056FunctionSubstitution], by
    intro env hc t hF e he
    obtain rfl : e = .var "x" := by simpa [rubi09_03Rule056FunctionSubstitution] using he
    rcases eq_or_ne t 0 with rfl | ht
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact ⟨trivial, by simpa [rubi09_03Rule056FunctionSubstitution, evalWithPowers, Function.update_self] using hv⟩
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds ht)] with v hv
      exact ⟨trivial, by simpa [rubi09_03Rule056FunctionSubstitution, evalWithPowers, Function.update_self] using hv⟩, ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := .complexWithHeads E
  refine principal_euler_substitution (r := rubi09_03Rule056FunctionSubstitution) rfl rfl rfl rfl (fun η => by trivial) (fun η => rfl) ?_
  intro env hcond
  have hc := And.intro (hcond (rubi09_03Rule056FunctionSubstitution.conditions[0]) (by simp [rubi09_03Rule056FunctionSubstitution]))
    (hcond (rubi09_03Rule056FunctionSubstitution.conditions[1]) (by simp [rubi09_03Rule056FunctionSubstitution]))
  refine ⟨_, fun v => rfl, fun x hF => ?_⟩
  have hG := hF
  euler_principal [rubi09_03Rule056FunctionSubstitution, I, P] at hc hG ⊢

  have hr : ∀ᶠ v in 𝓝 x, I.rootDefined (env "a" + env "b" * v + env "c" * v ^ 2) 2 := hG.1.1.mono fun v hv => by simpa [I, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff] using hv
  have hf : E.fnDefined "f" [x, I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2] := hG.1.2.self_of_nhds
  have hr0 := hr.self_of_nhds
  have x0 : x ≠ 0 := hG.2.self_of_nhds
  have hd : env "b" ^ 2 - 4 * env "a" * env "c" ≠ 0 := by
    have := hc
    exact fun h => this (by linear_combination h)
  have ha : ComplexFunctions.sqrt (env "a") ^ 2 = env "a" := by simp [ComplexFunctions.sqrt]
  obtain ⟨r1, r2, r3⟩ := hasStrictDerivAt_root_quadratic L (.complexWithHeads E) hd hr
  have r4 := (r3.const_add (-ComplexFunctions.sqrt (env "a"))).mul (hasStrictDerivAt_inv x0)
  dsimp only [I, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at r3 r4 r1 r2 hf
  generalize ComplexFunctions.sqrt (env "a" + env "b" * x + env "c" * x ^ 2) = R at *
  generalize hy : (-ComplexFunctions.sqrt (env "a") + R) * x⁻¹ = y at *
  obtain ⟨w0, ix, iR, i1⟩ := euler_substitution_of_sqrt_constant_coefficient hd ha r1 r2 x0 (by simpa only [neg_mul, one_mul] using hy.symm)
  simp only [neg_mul, one_mul] at w0 ix iR i1
  have w2 : (env "c" + -(y ^ 2)) ^ 2 ≠ 0 := pow_ne_zero 2 w0
  refine ⟨⟨hr0.2, Or.inl x0⟩, _, (by convert! r4 using 1), ?_, ?_, ?_⟩
  · intro h
    rw [h] at i1
    simp at i1
  · rw [ix, iR]
    tauto
  · rw [ix, iR]
    have i3 : (env "c" * ComplexFunctions.sqrt (env "a") + -1 * (env "b" * y) + ComplexFunctions.sqrt (env "a") * y ^ 2) * ((env "c" + -(y ^ 2)) ^ 2)⁻¹ = R * (env "c" + -(y ^ 2))⁻¹ := by
      rw [← iR, ← inv_pow]
      ring
    generalize E.fn "f" [x, R] = T
    linear_combination (-(2 * T * ((env "b" + 2 * env "c" * x) * (2 * R)⁻¹ * x⁻¹ + (-1 * ComplexFunctions.sqrt (env "a") + R) * -(x ^ 2)⁻¹))) * i3 - T * i1

theorem rubi09_03Rule057FunctionSubstitution_holds_complex :
    rubi09_03Rule057FunctionSubstitution.HoldsForAllExponentsWithHeads rubi09_03Rule057FunctionSubstitution.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule057FunctionSubstitution.heads], fun E _ => ?_⟩
  refine ⟨by simp [rubi09_03Rule057FunctionSubstitution], by simp [rubi09_03Rule057FunctionSubstitution], ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := .complexWithHeads E
  refine principal_euler_substitution (r := rubi09_03Rule057FunctionSubstitution) rfl rfl rfl rfl (fun η => by trivial) (fun η => rfl) ?_
  intro env hcond
  have hc := And.intro (hcond (rubi09_03Rule057FunctionSubstitution.conditions[0]) (by simp [rubi09_03Rule057FunctionSubstitution]))
    (hcond (rubi09_03Rule057FunctionSubstitution.conditions[1]) (by simp [rubi09_03Rule057FunctionSubstitution]))
  refine ⟨_, fun v => rfl, fun x hF => ?_⟩
  have hG := hF
  euler_principal [rubi09_03Rule057FunctionSubstitution, I, P] at hc hG ⊢

  have hr : ∀ᶠ v in 𝓝 x, I.rootDefined (env "a" + env "b" * v + env "c" * v ^ 2) 2 := hG.1.mono fun v hv => by simpa [I, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff] using hv
  have hf : E.fnDefined "f" [x, I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2] := hG.2.self_of_nhds
  have hr0 := hr.self_of_nhds
  have hd : env "b" ^ 2 - 4 * env "a" * env "c" ≠ 0 := by
    have := hc
    exact fun h => this (by linear_combination h)
  have ha : ComplexFunctions.sqrt (env "c") ^ 2 = env "c" := by simp [ComplexFunctions.sqrt]
  obtain ⟨r1, r2, r3⟩ := hasStrictDerivAt_root_quadratic L (.complexWithHeads E) hd hr
  have r4 := ((hasStrictDerivAt_id x).const_mul (ComplexFunctions.sqrt (env "c"))).add r3
  rw [mul_one] at r4
  dsimp only [I, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at r3 r4 r1 r2 hf
  generalize ComplexFunctions.sqrt (env "a" + env "b" * x + env "c" * x ^ 2) = R at *
  generalize hy : ComplexFunctions.sqrt (env "c") * x + R = y at *
  obtain ⟨w0, ix, iR, i1⟩ := euler_substitution_of_sqrt_leading_coefficient hd ha r1 r2 hy.symm
  simp only [neg_mul, one_mul] at ix iR
  have w2 : (env "b" + 2 * ComplexFunctions.sqrt (env "c") * y) ^ 2 ≠ 0 := pow_ne_zero 2 w0
  refine ⟨hr0.2, _, (by convert! r4 using 1), ?_, ?_, ?_⟩
  · intro h
    rw [h] at i1
    simp at i1
  · rw [ix, iR]
    tauto
  · rw [ix, iR]
    have i3 : (env "a" * ComplexFunctions.sqrt (env "c") + env "b" * y + ComplexFunctions.sqrt (env "c") * y ^ 2) * ((env "b" + 2 * ComplexFunctions.sqrt (env "c") * y) ^ 2)⁻¹ = R * (env "b" + 2 * ComplexFunctions.sqrt (env "c") * y)⁻¹ := by
      rw [← iR, ← inv_pow]
      ring
    generalize E.fn "f" [x, R] = T
    linear_combination (-(2 * T * (ComplexFunctions.sqrt (env "c") + (env "b" + 2 * env "c" * x) * (2 * R)⁻¹))) * i3 - T * i1

theorem rubi09_03Rule058FunctionSubstitution_holds_complex :
    rubi09_03Rule058FunctionSubstitution.HoldsForAllExponentsWithHeads rubi09_03Rule058FunctionSubstitution.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule058FunctionSubstitution.heads], fun E _ => ?_⟩
  refine ⟨by simp [rubi09_03Rule058FunctionSubstitution], by simp [rubi09_03Rule058FunctionSubstitution], ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := .complexWithHeads E
  refine principal_euler_substitution (r := rubi09_03Rule058FunctionSubstitution) rfl rfl rfl rfl (fun η => by trivial) (fun η => rfl) ?_
  intro env hcond
  have hc := And.intro (hcond (rubi09_03Rule058FunctionSubstitution.conditions[0]) (by simp [rubi09_03Rule058FunctionSubstitution]))
    (hcond (rubi09_03Rule058FunctionSubstitution.conditions[1]) (by simp [rubi09_03Rule058FunctionSubstitution]))
  refine ⟨_, fun v => rfl, fun x hF => ?_⟩
  have hG := hF
  euler_principal [rubi09_03Rule058FunctionSubstitution, I, P] at hc hG ⊢

  have hr : ∀ᶠ v in 𝓝 x, I.rootDefined (env "a" + env "b" * v + env "c" * v ^ 2) 2 := hG.1.mono fun v hv => by simpa [I, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff] using hv
  have hf : E.fnDefined "f" [x, I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2] := hG.2.self_of_nhds
  have hr0 := hr.self_of_nhds
  have hD : ComplexFunctions.sqrt (env "b" ^ 2 + -(4 * env "a" * env "c")) ≠ 0 := hc.1
  have hc0 : env "c" ≠ 0 := hc.2
  have hs : ComplexFunctions.sqrt (env "b" ^ 2 + -(4 * env "a" * env "c")) ^ 2 = env "b" ^ 2 + -(4 * env "a" * env "c") := by simp [ComplexFunctions.sqrt]
  have hd : env "b" ^ 2 - 4 * env "a" * env "c" ≠ 0 := by
    have := pow_ne_zero 2 hD
    exact fun h => this (by linear_combination hs + h)
  obtain ⟨r1, r2, r3⟩ := hasStrictDerivAt_root_quadratic L (.complexWithHeads E) hd hr
  have p0 := (euler_substitution_of_sqrt_discriminant hD (by simpa only [neg_mul, one_mul] using hs) hc0 r1 r2 rfl).1
  simp only [neg_mul, one_mul] at p0
  have r4 := (r3.const_mul (2 * env "c")).mul
    (hasStrictDerivAt_affine_inv p0)
  replace r4 := r4.congr_deriv (show _ = 2 * env "c" * ((env "b" + 2 * env "c" * x) * (2 * I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2)⁻¹) *
      (env "b" + -ComplexFunctions.sqrt (env "b" ^ 2 + -(4 * env "a" * env "c")) + 2 * env "c" * x)⁻¹ + 2 * env "c" * I.root (env "a" + env "b" * x + env "c" * x ^ 2) 2 *
        (-(2 * env "c") * ((env "b" + -ComplexFunctions.sqrt (env "b" ^ 2 + -(4 * env "a" * env "c")) + 2 * env "c" * x) ^ 2)⁻¹) by ring)
  dsimp only [I, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at r3 r4 r1 r2 hf
  generalize ComplexFunctions.sqrt (env "a" + env "b" * x + env "c" * x ^ 2) = R at *
  generalize hy : 2 * env "c" * R * (env "b" + -ComplexFunctions.sqrt (env "b" ^ 2 + -(4 * env "a" * env "c")) + 2 * env "c" * x)⁻¹ = y at *
  obtain ⟨-, w0, ix, iR, i1⟩ := euler_substitution_of_sqrt_discriminant hD (by simpa only [neg_mul, one_mul] using hs) hc0 r1 r2 (by simpa only [neg_mul, one_mul] using hy.symm)
  simp only [neg_mul, one_mul] at w0 i1
  simp only [neg_mul, one_mul] at ix iR
  generalize ComplexFunctions.sqrt (env "b" ^ 2 + -(4 * env "a" * env "c")) = S at *
  have ix' : (-((-env "b" + S) * y ^ 2) + (-(env "c" * S) + -(env "b" * env "c"))) *
      ((env "c" + -y ^ 2)⁻¹ * ((env "c")⁻¹ * 2⁻¹)) = x := by
    rw [← ix, mul_inv, mul_inv]
    ring
  refine ⟨⟨hr0.2, Or.inl p0⟩, _, (by convert! r4 using 1), ?_, ?_, ?_⟩
  · intro h
    simp only [neg_mul] at h
    rw [h] at i1
    norm_num at i1

  · rw [ix', iR]
    tauto
  · rw [ix', iR]
    have i3 : -(S * y * ((env "c" + -y ^ 2) ^ 2)⁻¹) = R * (env "c" + -y ^ 2)⁻¹ := by
      rw [← iR, ← inv_pow]
      ring
    have hh : 2 * (R * (env "c" + -y ^ 2)⁻¹ *
        (2 * env "c" * ((env "b" + 2 * env "c" * x) * (2 * R)⁻¹) * (env "b" + -S + 2 * env "c" * x)⁻¹ +
          2 * env "c" * R * (-(2 * env "c") * ((env "b" + -S + 2 * env "c" * x) ^ 2)⁻¹))) = 1 := by
      simpa only [neg_mul] using i1
    generalize E.fn "f" [x, R] = T
    rw [← i3] at hh
    linear_combination -T * hh

end

end OSR.Rubi
