module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.TrigonometricRadicands
import Mathlib.Data.String.Basic
import OSR.IntegrationFindings
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.SubstitutionInIntegralSums
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

section

set_option linter.unusedSimpArgs false

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings OSR.Rubi.Stated.Common Filter Topology

/-- RUBI 4.1.1.2 #38, where a - b sin(e + f x) is not 0 -/
def rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate : CalculusRule where
  id := "integration.rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:38"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g")) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.pow (.var "f") (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .root (.var "x") (.int 2)) (.pow (.app2 .add (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I3", (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["g", "e", "f", "a", "b"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 203904
  description := "RUBI 4.1.1.2 #38, where a - b sin(e + f x) is not 0"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:38" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#38"

/-- The heads `rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads : List HeadSemantics := []

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.conditions rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.body rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.excluded := by
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate] at hc
  obtain rfl := List.mem_singleton.1 he
  refine (L.fn.eventually_add_mul_sin_linear_ne_zero (env "a") (env "e") (b := -1 * env "b") (f := env "f") (mul_ne_zero (by norm_num) (by tauto)) (by tauto) t).mono fun v hv => ?_
  exact ⟨by simp [DefinedWithPowers], by simpa [evalWithPowers, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate] using hv⟩

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (T : TrigLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.conditions (undefinedAtZerosOf rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.body rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.excluded) rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.result rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.integrals rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.substs := by
  refine L.substitution_third (by rfl) (by decide) (by rfl) (by decide) (by rfl) (by decide) (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate, undefinedAtZerosOf, List.foldr_cons, List.foldr_nil, List.foldl_cons, List.foldl_nil] at hF hN ⊢
  slope_values [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨-, g0, f0, -, b0, rq, q0⟩ := hc
  obtain ⟨⟨rG, B0⟩, C0⟩ := hF
  have q := L.fn.sq (e + f * x)
  have V0 : g * I.cos (e + f * x) ≠ 0 := by
    have := T.cos_factor_ne_zero (a := 0) (b := g) (c := e) (d := f) (t := x) (hN.mono fun v hv => by rw [zero_add]; exact hv.1.1)
      (by simpa using g0) (.inl f0)
    rwa [zero_add] at this
  have RG := L.root_sq _ rG
  have G0 := L.root_ne_zero rG V0
  have Rq := L.root_sq _ rq
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hP : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) = -((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) := by
    linear_combination Rq - b ^ 2 * q
  have P0 : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) ≠ 0 := hP ▸ neg_ne_zero.2 (mul_ne_zero B0 C0)
  have X0 := left_ne_zero_of_mul P0
  have Y0 := right_ne_zero_of_mul P0
  have h3 : g ^ 2 * (a ^ 2 + -1 * b ^ 2) + b ^ 2 * (g * I.cos (e + f * x)) ^ 2 = g ^ 2 * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) := by
    linear_combination g ^ 2 * b ^ 2 * q
  have Z0 : g ^ 2 * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) ≠ 0 := mul_ne_zero (pow_ne_zero 2 g0) (mul_ne_zero B0 C0)
  have hi : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = -((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)))⁻¹ := by rw [← mul_inv, hP, inv_neg]
  have hk : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ - ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = 2 * b * I.cos (e + f * x) * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)))⁻¹ := by
    have : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ - ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = (((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) - ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))) * (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹) := by
      generalize ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) = X at *
      generalize ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) = Y at *
      field_simp
    rw [this, hi]
    ring
  rw [h3]
  refine ⟨a * g * (2 * b)⁻¹, -1 * a * g * (2 * b)⁻¹, b * g * f⁻¹,
    ⟨⟨⟨rG, rq⟩, mul_ne_zero G0 X0⟩, V0⟩, ⟨⟨⟨rG, rq⟩, mul_ne_zero G0 Y0⟩, V0⟩, ⟨⟨rG, Z0⟩, V0⟩, ?_, fun _ _ _ => ⟨⟨⟨mul_ne_zero h2 b0, mul_ne_zero h2 b0⟩, f0⟩, rfl⟩⟩
  have e1 : a * g * (2 * b)⁻¹ * (1 * ((I.root (g * I.cos (e + f * x)) 2) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)))⁻¹) + -1 * a * g * (2 * b)⁻¹ * (1 * ((I.root (g * I.cos (e + f * x)) 2) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)))⁻¹) =
      a * g * (2 * b)⁻¹ * (I.root (g * I.cos (e + f * x)) 2)⁻¹ * (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ - ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹) := by
    rw [mul_inv (I.root (g * I.cos (e + f * x)) 2), mul_inv (I.root (g * I.cos (e + f * x)) 2)]
    ring
  rw [e1, hk]
  simp only [zero_mul, zero_div, add_zero]
  generalize (I.root (-1 * a ^ 2 + b ^ 2) 2) = r at *
  generalize (I.root (g * I.cos (e + f * x)) 2) = G at *
  generalize I.sin (e + f * x) = s at *
  generalize I.cos (e + f * x) = c at *
  have C1 : a - b * s ≠ 0 := fun h => C0 (by linear_combination h)
  rw [show a + -1 * b * s = a - b * s by ring]
  linear_combination (norm := (field_simp; ring)) a * (G * ((a + b * s) * (a - b * s)))⁻¹ * RG

/-- Instance over both fields: `a = g = f = 1`, `b = 2`, and `e = 0`, near `x = 0`. -/
theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads], fun E _ => ⟨rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads], fun E _ => ⟨rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigLawsNearPoint.complexWithHeads E)⟩⟩

open OSR.Calculus in
/-- `rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.withConstantsOffCut with id := "integration.rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugateWithConstantsOffCut" }

/-- The heads of `rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugateWithConstantsOffCut`. -/
noncomputable def rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads

theorem rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate.heads]) rubi04_01_01_02Rule035SqrtCosOverLinearInSinSubstitutionNonzeroConjugate_holds_off_all_cuts

/-- RUBI 4.1.1.2 #39, where a - b sin(e + f x) is not 0 -/
def rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate : CalculusRule where
  id := "integration.rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:39"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2))) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "g")) (.pow (.var "f") (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .add (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))),
    ("I3", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.var "x") (.int 2)) (.app2 .add (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "x") (.int 2))))) (.int (-1)))))]
  substs := [("I3", (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["g", "e", "f", "a", "b"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.int 2)) (.int 0)]
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  priority := 203905
  description := "RUBI 4.1.1.2 #39, where a - b sin(e + f x) is not 0"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:39" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#39"

/-- The heads `rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate` uses, with their registered meanings. -/
noncomputable def rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads : List HeadSemantics := []

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.conditions rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.body rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.excluded := by
  intro env hcs t _ e he
  have hc := L.allConditionsHold_of_conditions_with_heads hcs
  slope_values [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate] at hc
  obtain rfl := List.mem_singleton.1 he
  refine (L.fn.eventually_add_mul_sin_linear_ne_zero (env "a") (env "e") (b := -1 * env "b") (f := env "f") (mul_ne_zero (by norm_num) (by tauto)) (by tauto) t).mono fun v hv => ?_
  exact ⟨by simp [DefinedWithPowers], by simpa [evalWithPowers, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate] using hv⟩

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (T : TrigLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.conditions (undefinedAtZerosOf rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.body rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.excluded) rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.result rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.integrals rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.substs := by
  refine L.substitution_third (by rfl) (by decide) (by rfl) (by decide) (by rfl) (by decide) (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate, undefinedAtZerosOf, List.foldr_cons, List.foldr_nil, List.foldl_cons, List.foldl_nil] at hF hN ⊢
  slope_values [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g at *
  obtain ⟨-, g0, f0, -, b0, rq, q0⟩ := hc
  obtain ⟨⟨rG, hB⟩, C0⟩ := hF
  have B0 := right_ne_zero_of_mul hB
  have q := L.fn.sq (e + f * x)
  have V0 : g * I.cos (e + f * x) ≠ 0 := by
    have := T.cos_factor_ne_zero (a := 0) (b := g) (c := e) (d := f) (t := x) (hN.mono fun v hv => by rw [zero_add]; exact hv.1.1)
      (by simpa using g0) (.inl f0)
    rwa [zero_add] at this
  have RG := L.root_sq _ rG
  have G0 := L.root_ne_zero rG V0
  have Rq := L.root_sq _ rq
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hP : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) = -((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) := by
    linear_combination Rq - b ^ 2 * q
  have P0 : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) ≠ 0 := hP ▸ neg_ne_zero.2 (mul_ne_zero B0 C0)
  have X0 := left_ne_zero_of_mul P0
  have Y0 := right_ne_zero_of_mul P0
  have h3 : g ^ 2 * (a ^ 2 + -1 * b ^ 2) + b ^ 2 * (g * I.cos (e + f * x)) ^ 2 = g ^ 2 * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) := by
    linear_combination g ^ 2 * b ^ 2 * q
  have Z0 : g ^ 2 * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x))) ≠ 0 := mul_ne_zero (pow_ne_zero 2 g0) (mul_ne_zero B0 C0)
  have hi : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = -((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)))⁻¹ := by rw [← mul_inv, hP, inv_neg]
  have hk : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ + ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = -(2 * (I.root (-1 * a ^ 2 + b ^ 2) 2)) * ((a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)))⁻¹ := by
    have : ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ + ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹ = (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) + ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))) * (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹) := by
      generalize ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)) = X at *
      generalize ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)) = Y at *
      field_simp
      ring
    rw [this, hi]
    ring
  rw [h3]
  refine ⟨-1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹, -1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹, b * g * f⁻¹,
    ⟨⟨⟨rG, rq⟩, mul_ne_zero G0 X0⟩, V0⟩, ⟨⟨⟨rG, rq⟩, mul_ne_zero G0 Y0⟩, V0⟩, ⟨⟨rG, mul_ne_zero G0 Z0⟩, V0⟩, ?_, fun _ _ _ => ⟨⟨⟨⟨rq, mul_ne_zero h2 q0⟩, rq, mul_ne_zero h2 q0⟩, f0⟩, rfl⟩⟩
  have e1 : -1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹ * (1 * ((I.root (g * I.cos (e + f * x)) 2) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x)))⁻¹) + -1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹ * (1 * ((I.root (g * I.cos (e + f * x)) 2) * ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x)))⁻¹) =
      -1 * a * (2 * (I.root (-1 * a ^ 2 + b ^ 2) 2))⁻¹ * (I.root (g * I.cos (e + f * x)) 2)⁻¹ * (((I.root (-1 * a ^ 2 + b ^ 2) 2) + b * I.cos (e + f * x))⁻¹ + ((I.root (-1 * a ^ 2 + b ^ 2) 2) + -1 * b * I.cos (e + f * x))⁻¹) := by
    rw [mul_inv (I.root (g * I.cos (e + f * x)) 2), mul_inv (I.root (g * I.cos (e + f * x)) 2)]
    ring
  rw [e1, hk]
  simp only [zero_mul, zero_div, add_zero]
  generalize (I.root (-1 * a ^ 2 + b ^ 2) 2) = r at *
  generalize (I.root (g * I.cos (e + f * x)) 2) = G at *
  generalize I.sin (e + f * x) = s at *
  generalize I.cos (e + f * x) = c at *
  have C1 : a - b * s ≠ 0 := fun h => C0 (by linear_combination h)
  rw [show a + -1 * b * s = a - b * s by ring]
  field_simp
  ring

/-- Instance over both fields: `a = g = f = 1`, `b = 2`, and `e = 0`, near `x = 0`. -/
theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads], fun E _ => ⟨rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated (InterpretationLaws.realWithHeads E), rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads], fun E _ => ⟨rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_excluded_points_isolated (InterpretationLaws.complexWithHeads E), rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_of_laws (InterpretationLaws.complexWithHeads E) (TrigLawsNearPoint.complexWithHeads E)⟩⟩

open OSR.Calculus in
/-- `rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.withConstantsOffCut with id := "integration.rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugateWithConstantsOffCut" }

/-- The heads of `rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugateWithConstantsOffCut`. -/
noncomputable def rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads

theorem rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate.heads]) rubi04_01_01_02Rule036OneOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroConjugate_holds_off_all_cuts

end OSR.Rubi

end
