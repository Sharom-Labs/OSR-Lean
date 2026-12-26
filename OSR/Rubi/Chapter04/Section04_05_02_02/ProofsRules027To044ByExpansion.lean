module

public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
public import OSR.Toolkit.CosecantReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Rubi.Chapter04.Section04_05.Lemmas
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.General
import OSR.Toolkit.HalfAngles
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.RealRule
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus
set_option maxHeartbeats 170000

theorem rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.body (rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals[0]!).2 (rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions[0]! ∈ rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions by simp [rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion])
  have g1 := guards _ (show rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions[1]! ∈ rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions by simp [rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion])
  clear guards
  norm_num [rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at g0 g1 hw ⊢
  generalize Real.sin (env "e" + env "f" * w) = sn at *
  simp only [← inv_pow] at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (a + b * s) ^ 2 = a + b * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (a + b * s) = u at *
  generalize hK : b*c + -(a*d) = k at *
  generalize hD : c+d*s = v at *
  have kn : k ≠ 0 := by assumption
  have vn : v ≠ 0 := by assumption
  have un : u ≠ 0 := by assumption
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [kn,vn,un]; grobner)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section04_05_02_02.secant_to_sine_power_product_identity (g s X Y : ℝ) (m n p : ℤ) (hs : s ≠ 0) (hg : g^(m+n) ≠ 0) :
    (g*s⁻¹)^p * X^m * Y^n =
      (g^(m+n))⁻¹ * ((g*s⁻¹)^(m+n+p) * (s*X)^m * (s*Y)^n) := by
  have hsplit : g^(m+n+p) = g^(m+n)*g^p := by
    by_cases hz : g=0
    · have hmn : m+n=0 := by
        by_contra hn
        simp [hz, zero_zpow _ hn] at hg
      simp [hmn]
    · exact zpow_add₀ hz _ _
  simp only [mul_zpow, inv_zpow, hsplit, zpow_add₀ hs (m+n) p, zpow_add₀ hs m n]
  field_simp

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p"))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "p", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .int (.var "n"),
    .ne (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int 0)]
  priority := 13528
  description := "RUBI 4.5.2.2 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:39" "4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n.m#39"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate.Holds .real := by
  refine SymbolicDerivative.scaled_rewriting_holds_with_definedness rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate.body (rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate.integrals[0]!).2
    (.app2 .mul (.int 1) (.pow (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have hmn : intValue? (env "m" + env "n") = some (m+n) :=
    (intValue?_eq_some_iff _ _).mpr (by simp [em,en])
  have hmnp : intValue? (env "m" + env "n" + env "p") = some (m+n+p) :=
    (intValue?_eq_some_iff _ _).mpr (by simp [em,en,ep])
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hg := hcs (rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate.conditions[3]!) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate])
  norm_num [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, hmn] at hg
  refine ⟨?_,?_,?_⟩
  · simpa [Defined, eval, FieldInterpretation.real, hmn, im] using hg
  · filter_upwards [hF] with v h
    simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hp, hm, hn, hmnp, RealFunctions.csc, one_div] at h ⊢
    let S := Real.sin (env "e"+env "f"*v)
    have hs : S ≠ 0 := by unfold S; tauto
    have base (a b : ℝ) : b+a*S = S*(a+b*S⁻¹) := by field_simp; ring
    have positiveSplit : m+n+p < 0 → env "g" ≠ 0 := by
      intro hneg hz
      have hsum : m+n=0 := by
        by_contra hne
        simp [hz, zero_zpow _ hne] at hg
      have hpneg : p<0 := by omega
      grind -ring
    simp only [show Real.sin (env "e"+env "f"*v) = S from rfl] at h ⊢
    simp only [base (env "a") (env "b"), base (env "c") (env "d"), mul_eq_zero, not_or]
    grind -ring
  · let S := Real.sin (env "e"+env "f"*t)
    have ht := hF.self_of_nhds
    simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hm, hn, hp] at ht
    have hs : S ≠ 0 := by unfold S; tauto
    have base (a b : ℝ) : b+a*S = S*(a+b*S⁻¹) := by field_simp; ring
    simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate, eval, FieldInterpretation.real, im, hmn, hmnp, hm, hn, hp, RealFunctions.csc, one_div]
    change (env "g"*S⁻¹)^p * (env "a"+env "b"*S⁻¹)^m * (env "c"+env "d"*S⁻¹)^n = _
    simp only [show Real.sin (env "e"+env "f"*t) = S from rfl, base (env "a") (env "b"), base (env "c") (env "d")]
    exact Section04_05_02_02.secant_to_sine_power_product_identity (env "g") S (env "a"+env "b"*S⁻¹) (env "c"+env "d"*S⁻¹)
      m n p hs hg.2

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.2.2 #44: rewriting as the same integral. -/
theorem rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated.conditions
      rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated.body rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated.result
      rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated_holds_real : rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated_holds_complex : rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated.HoldsForAllExponents .complex :=
  rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting
  _root_.OSR.Rubi.rubi04_05_02_02Rule001CscTimesTwoPowersOfLinearInCscClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.2.2 #39: rewriting as another integral. -/
theorem rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate.conditions
      rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate.body
      rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate.result rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨i, hi⟩, ⟨j, hj⟩, hg1, hg2⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hi
  obtain rfl := (I.toInt?_eq _ _).1 hj
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.fn .csc (e + f * x)) p := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .csc (e + f * x)) i := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.fn .csc (e + f * x)) j := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (e + f * x) := by tauto
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb4.mono fun x h => cscne _ h
  have e1 (a b z : 𝕜) (h : I.sin z ≠ 0) :
      a + b * I.fn .csc z = (b + a * I.sin z) * (I.sin z)⁻¹ := by
    rw [tri.2.2.1]
    field_simp
    ring
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined (b + a * I.sin (e + f * x)) i :=
    (hb2.and hs).mono fun x h => K.int_defined _ _
      (left_ne_zero_of_mul (e1 _ _ _ h.2 ▸ K.ne_zero _ _ h.1))
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c * I.sin (e + f * x)) j :=
    (hb3.and hs).mono fun x h => K.int_defined _ _
      (left_ne_zero_of_mul (e1 _ _ _ h.2 ▸ K.ne_zero _ _ h.1))
  have hb7 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.fn .csc (e + f * x)) (i + j + p) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (i + j) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hs0 := hs.self_of_nhds
  have h10 := K.ne_zero _ _ hb1.self_of_nhds
  have hg0 := left_ne_zero_of_mul h10
  rw [e1 _ _ _ hs0, e1 _ _ _ hs0, K.pow_eq_pow_mul_zpow (p := p) (i + j) h10 (by push_cast; ring),
    show (i : 𝕜) + j = ((i + j : ℤ) : 𝕜) by push_cast; ring, tri.2.2.1]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_add₀ hs0, zpow_add₀ hg0]
  have h3 := zpow_ne_zero i hg0
  have h4 := zpow_ne_zero j hg0
  field_simp

theorem rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_real : rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined

theorem rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_complex : rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.body rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  replace H10 := H10.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 3 H10 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := g * I.fn .csc (e + f * x)) (e := 5 * 2⁻¹) (r := I.root
      (g * I.fn .csc (e + f * x)) 2 * (g * I.fn .csc (e + f * x)) ^ 2) 2 H10
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_half_integer_exponent (v := g * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (g * I.fn .csc (e + f * x)) 2 * (g * I.fn .csc (e + f * x))) 1 (L.root_pow _ _ hr1
      (L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H14 (by
      linear_combination (c + I.fn .csc (e + f * x) * d) * h)
  refine ⟨⟨⟨⟨H13, Or.inr hp2.1⟩, ⟨H13, H12⟩, hn1⟩, ⟨H13, Or.inr hp2.1⟩, ⟨⟨H13, H12⟩, H13⟩, H14⟩,
      ⟨H8, H8⟩, ?_⟩
  have hn3 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H14 (by
      linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  have hn4 : c + d * I.fn .csc (e + f * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_real : rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_02_02Rule030CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.body rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 3 H9 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := g * I.fn .csc (e + f * x)) (e := 5 * 2⁻¹) (r := I.root
      (g * I.fn .csc (e + f * x)) 2 * (g * I.fn .csc (e + f * x)) ^ 2) 2 H9
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H13 (by
      linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  have hn2 : c + d * I.fn .csc (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H13 (by
      linear_combination (c + I.fn .csc (e + f * x) * d) * h)
  refine ⟨⟨⟨⟨⟨H12, hr1⟩, H12, H11⟩, H12, hn2⟩, ⟨⟨H12, hr1⟩, H12⟩, ⟨H12, H11⟩, hn3⟩, ⟨mul_ne_zero
      (H7) (H1), mul_ne_zero (H7) (H1)⟩, ?_⟩
  have hn5 : I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H9)
      (by linear_combination g * h)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H11
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by
      simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero,
        pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : b * c + -1 * (-(b * X1) + X3 ^ 2) * d = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_real : rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.conditions rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.body rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.result rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H4, hn10⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  replace H13 := H13.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H13 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (c + d * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x))) 1 H13
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H14 ⊢
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H4 hn3 (L.fn.csc_ne _ H9)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 = I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H11 hn5)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H13)))
  have hn7 := L.ne_zero_of_root_ne_zero hr1 (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H13))
  have hn8 : I.root (a + b * I.fn .csc (e + f * x)) 2 * (I.root (c + d * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x))) ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * (I.root (c + d * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x))) = I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 * (c + I.fn .csc (e + f * x) * d) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H11 hn5)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H13)))) (fun h => hn7 (by linear_combination h))
  refine ⟨⟨⟨H12, ⟨⟨H12, H11⟩, H12, hr1⟩, hn6⟩, ⟨H12, H12⟩, ⟨⟨H12, H11⟩, H12, Or.inr hp1.1⟩, hn8⟩, ⟨hn10, hn10⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn5)
  have hx2 : I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H13))
  have hx3 : c + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H11
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (c + d * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  obtain rfl : c = -(X1 * d) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(X1 * d) + X2 ^ 2) + -1 * d = D1 at *
  generalize eD2 : (-(X1 * d) + X2 ^ 2) + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_real : rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_02_02Rule037CscTimesSqrtOfLinearInCscOverThreeHalvesPowerOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.body rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H4, H8⟩ := hc
  obtain ⟨H9, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H4 hn3 (L.fn.csc_ne _ H9)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨⟨H12, ⟨H12, H11⟩, (L.root_ne_zero H11 hn5)⟩, H12, ⟨⟨H12, H11⟩, H12⟩, H13⟩, ⟨H8, H8⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn5)
  have hn7 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H13 (by linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  have hn8 : c + d * I.fn .csc (e + f * x) ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_real : rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion.conditions rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion.body rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion.result rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have H4 := hc
  obtain ⟨H7, ⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hn1 : I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H12 (by linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  refine ⟨⟨⟨H10, ⟨⟨H10, H9⟩, H10, H11⟩, H12⟩, ⟨H10, H10, H9⟩, ⟨H10, H11⟩, hn1⟩, ⟨H4, H4⟩, ?_⟩
  have hn3 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H12 (by linear_combination I.root (c + d * I.fn .csc (e + f * x)) 2 * h)
  have hs1 := L.root_sq _ H9
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion_holds_real : rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_02_02Rule036CscSquaredOverTwoSqrtsOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.body rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.result rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H3, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H12 H13
  have hn2 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn3 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn4 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn2) (hn3)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H3 hn4 (L.fn.csc_ne _ H8)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2.2) (by linear_combination 1 * h)
  have hn6 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 = I.root (a + b * I.fn .csc (e + f * x)) 2 * I.root (c + d * I.fn .csc (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H10 hn6)) (H13)
  refine ⟨⟨⟨H11, ⟨⟨H11, H10⟩, H11, H12⟩, hn7⟩, ⟨H11, H11, H12⟩, ⟨H11, H10⟩, (L.root_ne_zero H10 hn6)⟩, ⟨H7, H7⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 hn6)
  have hs1 := L.root_sq _ H10
  have hs2 := L.root_sq _ H12
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(X1 * d) + X3 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_real : rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.HoldsForAllExponents .complex := rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 500000

theorem rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.Holds .real := by
  apply Toolkit.holds_real_const_mul_integral_add_const_mul_integral rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.body (rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.integrals[0]!).2 (rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards t source
  have g1 := guards _ (show rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions[0]! ∈ rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion])
  have g2 := guards _ (show rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions[2]! ∈ rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion])
  have g3 := guards _ (show rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions[1]! ∈ rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion.conditions by simp [rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion])
  clear guards
  have hn : ∀ᶠ w in 𝓝 t, 0 ≤ env "a" + env "b" * (Real.sin (env "e" + env "f"*w))⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion, Defined, eval, FieldInterpretation.real,RealFunctions.csc] at hw
    tauto
  have hw := source.self_of_nhds
  clear source
  norm_num [rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion, rubi04_05_02_02Rule032CscTimesSqrtOfLinearInCscOverSqrtOfLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc, _root_.OSR.Toolkit.conditionFNonzeroOrASineEPlusBNonzero] at g1 g2 g3 hw ⊢
  try casesm* _ ∧ _
  have hp := Section04_05.linear_csc_pos_of_eventually_nonneg g1 g3 (by assumption) hn
  clear hn
  generalize Real.sin (env "e" + env "f"*t) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  have hu := Real.sqrt_ne_zero'.2 hp
  have su := Real.sq_sqrt hp.le
  generalize Real.sqrt (a + b*s) = u at *
  have sv := Real.sq_sqrt (show 0 ≤ c + d*s by assumption)
  generalize Real.sqrt (c + d*s) = v at *
  have hd : d ≠ 0 := g2
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)



end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem csc_power_three_halves {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {u : 𝕜} (h : P.powDefined u (3 * 2⁻¹)) :
    I.rootDefined u 2 ∧ u ≠ 0 ∧ I.root u 2 ≠ 0 ∧ P.pow u (3 * 2⁻¹) = u * I.root u 2 := by
  have u0 := L.pow.ne_zero _ _ h
  have hr : I.rootDefined u 2 := L.root_of_half u _ 2 h (by norm_num)
  refine ⟨hr, u0, fun e => u0 (by rw [← L.root_sq u hr, e]; ring), ?_⟩
  rw [show (3 : 𝕜) * 2⁻¹ = 2⁻¹ + ((1 : ℤ) : 𝕜) by push_cast; norm_num, L.pow.pow_add_int _ _ _ u0, L.pow_half u u0, zpow_one, mul_comm]

/-- RUBI 4.5.2.2 #26, off the branch cut of the new base -/
def rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts : CalculusRule := { rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewriting with
  id := "integration.rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  description := "RUBI 4.5.2.2 #26, off the branch cut of the new base" }

/-- The heads `rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.conditions F' rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.result rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env _ x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts] at hF ⊢
  slope_values [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewriting] at hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "c" = c, env "g" = g at *
  obtain ⟨⟨hd, hu⟩, ⟨⟨-, hA⟩, -⟩, h0⟩ := hF
  obtain ⟨hu, u0, R0, eu⟩ := csc_power_three_halves L (hu.resolve_left fun ⟨n, hn, _⟩ => three_half_ne_int n hn)
  have hz' : I.rootDefined (b + a * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 hz (by norm_num)
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.root_ne_zero hz' w0
  obtain ⟨A0, k0⟩ := mul_ne_zero_iff.1 h0
  have d0 := left_ne_zero_of_mul u0
  have s0 := L.fn.csc_ne _ hd
  have g1 := FunctionHasDerivativeAt.csc L.fn hd rfl
  have v0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have rA := L.ne_zero_of_root_ne_zero hA A0
  have n0 : d + c * I.sin (e + f * x) ≠ 0 := by
    intro h
    rw [L.fn.csc_eq] at k0
    exact k0 (by field_simp; linear_combination h)
  refine ⟨⟨hz', mul_ne_zero W0 n0⟩, ⟨⟨⟨d0, ⟨d0, hd, v0, g1⟩, hu⟩, w0, hz'⟩, ⟨hd, rA, g1⟩, hA⟩, ?_, ?_⟩
  · rw [L.fn.cot_eq, L.fn.csc_eq]
    generalize I.sin (e + f * x) = s at *
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring]
    obtain ⟨W, hW⟩ : ∃ W, W = b + a * s := ⟨_, rfl⟩
    rw [← hW] at w0 ⊢
    field_simp
    rw [hW]
    ring
  · rw [eu, L.fn.csc_eq]
    generalize I.root (g * (I.sin (e + f * x))⁻¹) 2 = R at *
    generalize I.root (a + b * (I.sin (e + f * x))⁻¹) 2 = Q at *
    generalize I.root (b + a * I.sin (e + f * x)) 2 = W at *
    generalize I.sin (e + f * x) = s at *
    rw [show c + d * s⁻¹ = (d + c * s) * s⁻¹ by field_simp; ring]
    field_simp

theorem rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.body rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  simp only [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts] at hc
  slope_values [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewriting] at hc
  simp only [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun _ => by slope_values [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts],
    (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "e") (b := env "f")
        (by tauto)).const_mul (c := env "a") (by tauto)).const_add (env "b")).congr
      fun _ => by slope_values [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts]⟩


/-- Instance: `e = π/2 − 1`, `a = d = 2`, `b = c = f = g = 1`, at `x = 1`.
The new radicand is `3`, and both denominators are nonzero. -/
theorem rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.heads rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.heads]) rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts]))

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_complex : rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int 0))]
    (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting, rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      have h1 := h (.int (.var "n")) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, h1, FieldInterpretation.complex] at h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact Or.inr ⟨by assumption, n0 + n1, by push_cast; rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_real : rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int 0))]
    (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting, rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      have h1 := h (.int (.var "n")) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, h1, FieldInterpretation.real] at h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact Or.inr ⟨by assumption, n0 + n1, by push_cast; rfl⟩
        | (rw [← Int.cast_add, Real.rpow_intCast]; exact zpow_ne_zero _ (by assumption))
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_real_integer_exponents : rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int 0))]
    (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting, rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "m")) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      have h1 := h (.int (.var "n")) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      have h3 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      have hs : OSR.intValue? ((n0 : ℝ) + n1) = some (n0 + n1) := (intValue?_eq_some_iff _ _).2 (by push_cast; rfl)
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, h1, hs, FieldInterpretation.real] at h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_real_integer_exponents

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_cosecant_root_split {A B s : ℝ} (hA : 0 ≤ A) (h : B = A * s) :
    √|B| = √A * √|s| := by
  rw [h, abs_mul, abs_of_nonneg hA, Real.sqrt_mul hA]

/-- Real form using the absolute value of the new radicand. -/
def rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewriting with
    id := "integration.rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAbsoluteValueForm"
    result := .app2 .mul (.app2 .mul (.var "g") (.app2 .root (.app1 .abs (.var "g")) (.int 2))) (.var "I1")
    integrals := [("I1", (.pow (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int 2))
      (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))]
    description := "Real cosecant rewriting using the absolute value of the new radicand" }

/-- Instance: `a = d = 2`, `b = c = f = g = 1`, `e = π/2 − 1`, and `x = 1`.
The source radicand is `3`, and the linear denominators are nonzero. -/
theorem rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAbsoluteValueForm_holds_real : rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAbsoluteValueForm.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAbsoluteValueForm] at hc hF ⊢
  slope_values [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals, TermIsDefined, exprValue,
    Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false,
    L.pow.pow_neg_one, real_root_two, real_root_defined_two, real_interpretation_abs_eq,
    real_abs_defined, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.reduceLT, zpow_neg_one, mul_eq_zero, not_or, and_true, true_and, one_mul] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "c" = c, env "g" = g at *
  have hs := L.fn.csc_ne _ hF.1.1
  rw [L.fn.csc_eq] at hF ⊢
  generalize FieldInterpretation.real.sin (e + f * x) = s at hs hF ⊢
  have hB : b + a * s = (a + b * s⁻¹) * s := by field_simp; ring
  have hC := real_cosecant_root_split hF.2.1.1.2 hB
  have hpow := hF.1.2.resolve_left fun ⟨n, hn, _⟩ => three_half_ne_int n hn
  change (0 < g * s⁻¹ ∨ g * s⁻¹ ≠ 0 ∧ ∃ k : ℤ, (3 * 2⁻¹ : ℝ) = k) at hpow
  have hg := hpow.resolve_right fun ⟨_, k, hk⟩ => three_half_ne_int k hk
  have hH : g = (g * s⁻¹) * s := by field_simp
  have hG := real_cosecant_root_split hg.le hH
  have hQ : d + c * s = (c + d * s⁻¹) * s := by field_simp; ring
  have hs' : √|s| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hs)).ne'
  have hbn : √|b + a * s| ≠ 0 := by rw [hC]; exact mul_ne_zero hF.2.2.1 hs'
  have hqn : d + c * s ≠ 0 := by rw [hQ]; exact mul_ne_zero hF.2.2.2 hs
  refine ⟨⟨abs_nonneg _, fun _ => ⟨hbn, hqn⟩⟩, abs_nonneg _, ?_⟩
  change _ = (g * s⁻¹) ^ (3 * 2⁻¹ : ℝ) * _
  rw [show (3 * 2⁻¹ : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hg,
    Real.rpow_one, ← Real.sqrt_eq_rpow, hG, hC, hQ]
  field_simp [hF.2.2.1, hF.2.2.2]

private theorem half_integer_not_integer {m : ℝ} (h : ∃ j : ℤ, m + -2⁻¹ = j) (k : ℤ) : m ≠ k := by
  intro hm
  obtain ⟨j, hj⟩ := h
  apply three_half_ne_int (K := ℝ) (k - j + 1)
  push_cast
  rw [hm] at hj
  linarith

/-- Real half-integral powers of the two transferred bases, with the sine sign retained in the integer power. -/
def rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAbsoluteValueForm"
    result := .var "I1"
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "m"))
      (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "n")))
      (.pow (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p"))
        (.pow (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.var "n")))) (.int (-1))))]
    description := "Real cosecant rewriting with absolute radicands and the integer sine power" }

/-- Instance: `a = d = 2`, `b = c = f = 1`, `e = π/2 − 1`, `x = 1`,
`m = n = 1/2`, and `p = −2`. Both original and transferred linear bases are `3`. -/
theorem rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAbsoluteValueForm_holds_real : rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAbsoluteValueForm.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAbsoluteValueForm] at hc hF ⊢
  slope_values [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals, TermIsDefined, exprValue,
    Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false,
    L.pow.pow_neg_one, real_interpretation_abs_eq, real_abs_defined, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, Int.reduceLT, zpow_neg_one, mul_eq_zero, not_or, and_true, true_and, one_mul,
    neg_one_mul, zero_add, add_zero, Expr.closed, Bool.and_false, Bool.false_eq_true, false_and, false_or, forall_true_left] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  have hs := L.fn.csc_ne _ hF.1.1.1
  rw [L.fn.csc_eq] at hF ⊢
  generalize FieldInterpretation.real.sin (e + f * x) = s at hs hF ⊢
  obtain ⟨_, hm, hn, hp, _⟩ := hc
  have hA : 0 < a + b * s⁻¹ := hF.1.2.2.resolve_right fun ⟨_, k, hk⟩ => half_integer_not_integer hm k hk
  have hC : 0 < c + d * s⁻¹ := hF.2.2.resolve_right fun ⟨_, k, hk⟩ => half_integer_not_integer hn k hk
  have hBs : |b + a * s| = (a + b * s⁻¹) * |s| := by
    rw [show b + a * s = (a + b * s⁻¹) * s by field_simp; ring, abs_mul, abs_of_pos hA]
  have hDs : |d + c * s| = (c + d * s⁻¹) * |s| := by
    rw [show d + c * s = (c + d * s⁻¹) * s by field_simp; ring, abs_mul, abs_of_pos hC]
  have hs' := abs_pos.2 hs
  have hsp : PowerExtension.real.powDefined s p := .inr ⟨hs, hp⟩
  have hsmn : PowerExtension.real.powDefined |s| (m + n) := .inl hs'
  refine ⟨⟨⟨.inl ?_, .inl ?_⟩, ⟨hsp, hsmn⟩, ?_⟩, ?_⟩
  · rw [hBs]; exact mul_pos hA hs'
  · rw [hDs]; exact mul_pos hC hs'
  · obtain ⟨j, rfl⟩ := hp
    exact ⟨by rw [PowerExtension.real_pow_int]; exact zpow_ne_zero _ hs,
      (Real.rpow_pos_of_pos hs' _).ne'⟩
  · change |b + a * s| ^ m * |d + c * s| ^ n * (s ^ p * |s| ^ (m + n))⁻¹ =
      (s⁻¹) ^ p * (a + b * s⁻¹) ^ m * (c + d * s⁻¹) ^ n
    obtain ⟨j, rfl⟩ := hp
    rw [Real.rpow_intCast, Real.rpow_intCast, inv_zpow, hBs, hDs,
      Real.mul_rpow hA.le hs'.le, Real.mul_rpow hC.le hs'.le, Real.rpow_add hs']
    have h1 := (Real.rpow_pos_of_pos hs' m).ne'
    have h2 := (Real.rpow_pos_of_pos hs' n).ne'
    field_simp

private theorem half_power_factors {E : HeadInterpretation ℂ} {u m : ℂ} {j : ℤ}
    (hm : m = 2⁻¹ + (j : ℂ)) (h : (PowerExtension.complexWithHeads E).powDefined u m) :
    (FieldInterpretation.complex.withHeadInterpretation E).rootDefined u 2 ∧ u ≠ 0 ∧
      (PowerExtension.complexWithHeads E).pow u m =
        (FieldInterpretation.complex.withHeadInterpretation E).root u 2 * u ^ j := by
  let L := InterpretationLaws.complexWithHeads E
  have hu := L.pow.ne_zero _ _ h
  rw [hm] at h ⊢
  have hh := (L.powDefined_add_int_iff j).1 h
  refine ⟨L.root_of_half _ _ 1 hh (by norm_num), hu, ?_⟩
  rw [L.pow.pow_add_int _ _ _ hu, L.pow_half _ hu]

/-- Complex cosecant rewriting off both transferred radicals' cuts. -/
def rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts"
    offCutComplex := [(.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
    description := "Cosecant rewriting off both new square-root cuts" }

/-- The rewriting uses no additional heads. -/
def rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting.conditions rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), .var "m"), ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), .var "n")]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting.conditions F' rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting.result rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  obtain ⟨_, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩, _⟩ := hc
  have hj' : m = 2⁻¹ + (j : ℂ) := by linear_combination hj
  have hk' : n = 2⁻¹ + (k : ℂ) := by linear_combination hk
  have hi : m + n + p = ((j + k + l + 1 : ℤ) : ℂ) := by
    rw [hj', hk', hl]
    push_cast
    ring
  have hd := hF.1.1.1
  have hderiv := FunctionHasDerivativeAt.csc L.fn hd rfl
  have hs := L.fn.csc_ne _ hd
  obtain ⟨hA, hAn, hAE⟩ := half_power_factors hj' hF.1.2.2
  obtain ⟨hC, hCn, hCE⟩ := half_power_factors hk' hF.2.2
  obtain ⟨hB, hBn, hBE⟩ := half_power_factors hj' hz.1
  obtain ⟨hD, hDn, hDE⟩ := half_power_factors hk' hz.2
  have hsi : P.powDefined (I.sin (e + f * x)) (m + n + p) := by
    rw [hi]
    exact L.pow.int_defined _ _ hs
  refine ⟨⟨hz, hsi, ?_⟩,
    ⟨⟨⟨hDn, hD⟩, ⟨hd, hAn, hderiv⟩, hA⟩, ⟨hBn, hB⟩, ⟨hd, hCn, hderiv⟩, hC⟩, ?_, ?_⟩
  · rw [hi, L.pow.pow_int]
    exact zpow_ne_zero _ hs
  · rw [L.fn.cot_eq, L.fn.csc_eq]
    generalize I.sin (e + f * x) = s at hs hBn hDn ⊢
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring,
      show c + d * s⁻¹ = (d + c * s) * s⁻¹ by field_simp; ring]
    generalize I.cos (e + f * x) = w
    generalize hW : b + a * s = W at hBn ⊢
    generalize hZ : d + c * s = Z at hDn ⊢
    field_simp
    rw [← hW, ← hZ]
    ring
  · rw [hBE, hDE, hAE, hCE, hi, hl, L.pow.pow_int, L.pow.pow_int, L.fn.csc_eq, inv_zpow]
    have hDr := L.root_ne_zero hD hDn
    have hBr := L.root_ne_zero hB hBn
    have hCr := L.root_ne_zero hC hCn
    have hDsq := L.root_sq _ hD
    have hCsq := L.root_sq _ hC
    rw [L.fn.csc_eq] at hCr hCsq
    generalize I.sin (e + f * x) = s at hs hDr hBr hCr hDsq hCsq ⊢
    generalize I.root (a + b * s⁻¹) 2 = A at *
    generalize I.root (c + d * s⁻¹) 2 = C at hCr hCsq ⊢
    generalize I.root (b + a * s) 2 = B at hBr ⊢
    generalize I.root (d + c * s) 2 = D at hDr hDsq ⊢
    have hfactorA : b + a * s = (a + b * s⁻¹) * s := by field_simp; ring
    have hfactorC : d + c * s = (c + d * s⁻¹) * s := by field_simp; ring
    rw [hfactorA, hfactorC, mul_zpow, mul_zpow, zpow_add₀ hs, zpow_add₀ hs, zpow_add₀ hs,
      zpow_one]
    have hR : D ^ 2 = C ^ 2 * s := by rw [hDsq, hCsq, hfactorC]
    generalize (a + b * s⁻¹) ^ j = U
    generalize (c + d * s⁻¹) ^ k = V
    field_simp
    linear_combination A * U * V * hR

theorem rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.body rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  simp only [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts] at hc
  slope_values [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc
  simp only [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  have hs := hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "e") (b := env "f") (by tauto)
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun _ => by slope_values [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts],
      ((hs.const_mul (c := env "a") (by tauto)).const_add (env "b")).congr fun _ => by slope_values [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]⟩
  · exact ⟨.of_forall fun _ => by slope_values [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts],
      ((hs.const_mul (c := env "c") (by tauto)).const_add (env "d")).congr fun _ => by slope_values [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]⟩

/-- Instance: `a = d = 2`, `b = c = f = 1`, `e = π/2 − 1`, `x = 1`,
`m = n = 1/2`, and `p = −2`. Both new bases are `3`. -/
theorem rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.heads rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts .complex :=
  holdsForAllExponentsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.heads])
    rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (Or.inl rfl)
    fun E => rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws E
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]))

/-- Transfer the two affine bases by multiplying by `|s|`, retaining a sign in the constant factor. -/
private theorem real_cosecant_transfer {a b c d g m n p s σ : ℝ} (hs : s ≠ 0)
    (hσ : |s| = σ * s) (hmnp : m + n + p = 0)
    (hG : PowerExtension.real.powDefined (g * s⁻¹) p)
    (hA : PowerExtension.real.powDefined (a + b * s⁻¹) m)
    (hC : PowerExtension.real.powDefined (c + d * s⁻¹) n) :
    PowerExtension.real.powDefined (σ * (b + a * s)) m ∧
    PowerExtension.real.powDefined (σ * (d + c * s)) n ∧
    PowerExtension.real.powDefined (σ * g) p ∧
    (σ * g) ^ p * ((σ * (b + a * s)) ^ m * (σ * (d + c * s)) ^ n) =
      (g * s⁻¹) ^ p * (a + b * s⁻¹) ^ m * (c + d * s⁻¹) ^ n := by
  have hpos := abs_pos.2 hs
  have hAe : σ * (b + a * s) = |s| * (a + b * s⁻¹) := by rw [hσ]; field_simp; ring
  have hCe : σ * (d + c * s) = |s| * (c + d * s⁻¹) := by rw [hσ]; field_simp; ring
  have hGe : σ * g = |s| * (g * s⁻¹) := by rw [hσ]; field_simp
  obtain ⟨hAd, hAv⟩ := RealRule.mul_rpow (.inl hpos) hA
  obtain ⟨hCd, hCv⟩ := RealRule.mul_rpow (.inl hpos) hC
  obtain ⟨hGd, hGv⟩ := RealRule.mul_rpow (.inl hpos) hG
  refine ⟨hAe ▸ hAd, hCe ▸ hCd, hGe ▸ hGd, ?_⟩
  rw [hAe, hCe, hGe, hAv, hCv, hGv]
  have h1 : |s| ^ m * |s| ^ n * |s| ^ p = 1 := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, hmnp, Real.rpow_zero]
  linear_combination ((g * s⁻¹) ^ p * (a + b * s⁻¹) ^ m * (c + d * s⁻¹) ^ n) * h1

/-- Real transfer by a positive scale, even on intervals where the sine is negative. -/
def rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm : CalculusRule :=
  { rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm"
    result := .app2 .mul (.pow (.app2 .mul (.app2 .mul (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))) (.var "g")) (.var "p")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.app2 .mul (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))) (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "m"))
      (.pow (.app2 .mul (.app2 .mul (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))) (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "n")))]
    description := "Real cosecant rewriting with sign-adjusted sine bases" }

/-- Instance: `a = d = 2`, `b = c = f = g = 1`, `e = π/2 − 1`, `x = 1`,
`m = 1`, `n = 1/2`, and `p = −3/2`. All three original bases are positive. -/
theorem rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm_holds_real : rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  have source_sine : ∀ x : ℝ, TermIsDefined FieldInterpretation.real PowerExtension.real
      (Function.update env "x" x) rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting.body →
      FieldInterpretation.real.sin (env "e" + env "f" * x) ≠ 0 := by
    intro x hF
    slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting] at hF
    exact L.fn.csc_ne _ hF.1.1.1
  let S := fun x : ℝ => FieldInterpretation.real.sin (env "e" + env "f" * x)
  have hs : S t ≠ 0 := source_sine t hT
  have hS : ContinuousAt S t := (Real.continuous_sin.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousAt
  refine ⟨PowerExtension.real.pow (|S t| / S t * env "g") (env "p"), ?_⟩
  filter_upwards [hS.eventually (eventually_abs_eq_sign_mul hs)] with x hx hF
  have hxs := hx.1
  have hxv : |S x| * (S x)⁻¹ = |S t| / S t := by rw [hx.2]; field_simp
  simp only [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm] at hc hF ⊢
  slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, TermIsDefined, exprValue, Function.update_self, Function.update_of_ne,
    String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false, L.pow.pow_neg_one,
    real_interpretation_abs_eq, real_abs_defined, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
    Int.reduceLT, zpow_neg_one, Expr.closed, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    and_true, true_and, forall_true_left] at hF ⊢
  rw [L.fn.csc_eq] at hF ⊢
  change |FieldInterpretation.real.sin (env "e" + env "f" * x)| * _ = _ at hxv
  rw [hxv]
  obtain ⟨hA, hC, hG, hV⟩ := real_cosecant_transfer hxs hx.2 hc.2.1 hF.1.1.2 hF.1.2.2 hF.2.2
  exact ⟨⟨⟨hxs, hA⟩, hxs, hC⟩, ⟨hxs, hG⟩, rfl, hV⟩

/-- Real transfer by a positive scale, even on intervals where the sine is negative. -/
def rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm : CalculusRule :=
  { rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm"
    result := .app2 .mul (.pow (.app2 .mul (.app2 .mul (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))) (.var "g")) (.var "p")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.app2 .mul (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))) (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "m"))
      (.pow (.app2 .mul (.app2 .mul (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))) (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "n")))]
    description := "Real cosecant rewriting with sign-adjusted sine bases" }

/-- Instance: `a = d = 2`, `b = c = f = g = 1`, `e = π/2 − 1`, `x = 1`,
`m = 1/2`, `n = 1/2`, and `p = −1`. All three original bases are positive. -/
theorem rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm_holds_real : rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  have source_sine : ∀ x : ℝ, TermIsDefined FieldInterpretation.real PowerExtension.real
      (Function.update env "x" x) rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting.body →
      FieldInterpretation.real.sin (env "e" + env "f" * x) ≠ 0 := by
    intro x hF
    slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting] at hF
    exact L.fn.csc_ne _ hF.1.1.1
  let S := fun x : ℝ => FieldInterpretation.real.sin (env "e" + env "f" * x)
  have hs : S t ≠ 0 := source_sine t hT
  have hS : ContinuousAt S t := (Real.continuous_sin.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousAt
  refine ⟨PowerExtension.real.pow (|S t| / S t * env "g") (env "p"), ?_⟩
  filter_upwards [hS.eventually (eventually_abs_eq_sign_mul hs)] with x hx hF
  have hxs := hx.1
  have hxv : |S x| * (S x)⁻¹ = |S t| / S t := by rw [hx.2]; field_simp
  simp only [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm] at hc hF ⊢
  slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, TermIsDefined, exprValue, Function.update_self, Function.update_of_ne,
    String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false, L.pow.pow_neg_one,
    real_interpretation_abs_eq, real_abs_defined, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
    Int.reduceLT, zpow_neg_one, Expr.closed, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    and_true, true_and, forall_true_left] at hF ⊢
  rw [L.fn.csc_eq] at hF ⊢
  change |FieldInterpretation.real.sin (env "e" + env "f" * x)| * _ = _ at hxv
  rw [hxv]
  obtain ⟨hA, hC, hG, hV⟩ := real_cosecant_transfer hxs hx.2 hc.2.1 hF.1.1.2 hF.1.2.2 hF.2.2
  exact ⟨⟨⟨hxs, hA⟩, hxs, hC⟩, ⟨hxs, hG⟩, rfl, hV⟩

end OSR.Rubi
