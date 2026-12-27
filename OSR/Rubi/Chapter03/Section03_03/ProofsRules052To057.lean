module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules042To057OfTwoFactorsOfLinearInLogOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearSubstitution
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:46"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))) (.var "r")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "l") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "r")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "e") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "l")))) (.pow (.var "l") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "l") (.int (-1))))) (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "j") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "i")) (.var "l")))) (.pow (.var "l") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "j") (.var "x")) (.pow (.var "l") (.int (-1))))) (.var "m"))))))))]
  substs := [("I1", (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "r"]
  conditions := [.int (.var "r"),
    .ne (.var "l") (.int 0)]
  priority := 19391
  description := "RUBI 3.3 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:46" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#46"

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
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- RUBI rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate: `x ↦ k + l x`, up to identities on 2 subterms. -/
theorem rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals
      rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions, k.Holds I env) → env "l" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "l") (.int 0)) (by simp [rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body (rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals.head!.2) (c := "k") (d := "l")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have e1 : rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))), ("y2", (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))))] ((.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))) (.var "r")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "y1") (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.var "y2") (.var "m")))))))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "k" "l")] (rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "e") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "l")))) (.pow (.var "l") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x")))) (.pow (.var "l") (.int (-1)))))), ("y2", (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "j") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "i")) (.var "l")))) (.pow (.var "l") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "j") (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x")))) (.pow (.var "l") (.int (-1))))))] ((.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))) (.var "r")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "y1") (.var "n"))))))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.var "y2") (.var "m")))))))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil))
        · simp [eval, Function.update, hm1]
          field_simp
          first
          | ring
        · simp [eval, Function.update, hm1]
          field_simp
          first
          | ring
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp [Defined, eval, hm1, hd])

theorem rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .real := rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .complex := rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.3 #47: rewriting as the same integral. -/
theorem rubi03_03Rule057LinearPowerTimesTwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule057LinearPowerTimesTwoPowersOfLinearInLogOfLinearPowerUnevaluated.conditions
      rubi03_03Rule057LinearPowerTimesTwoPowersOfLinearInLogOfLinearPowerUnevaluated.body rubi03_03Rule057LinearPowerTimesTwoPowersOfLinearInLogOfLinearPowerUnevaluated.result
      rubi03_03Rule057LinearPowerTimesTwoPowersOfLinearInLogOfLinearPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_03Rule057LinearPowerTimesTwoPowersOfLinearInLogOfLinearPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "l" = l, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_03Rule057LinearPowerTimesTwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_real : rubi03_03Rule057LinearPowerTimesTwoPowersOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_03Rule057LinearPowerTimesTwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_03Rule057LinearPowerTimesTwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_complex : rubi03_03Rule057LinearPowerTimesTwoPowersOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_03Rule057LinearPowerTimesTwoPowersOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.3 #46: rewriting as another integral. -/
theorem rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions
      rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result
      rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "l" = l, env "m" = m, env
    "n" = n, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨hi1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (k + l * t), P.powDefined x r :=
    K.defined_nhds _ _ hba.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (k + l * t), P.powDefined ((d * l + (-(e * k))) * l⁻¹ + e * x * l⁻¹) n :=
    ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹) n
      have hw := hbb.self_of_nhds
      rw [show d + e * t = (d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hsa1 : (d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹ = d + e * t := by
    field_simp
    grind
  have hu3 : ∀ᶠ x in 𝓝 (k + l * t), I.lnDefined (c * P.pow
    ((d * l + (-(e * k))) * l⁻¹ + e * x * l⁻¹) n) :=
    ((K.hasDerivAt_comp_div (f := fun x => (d * l + (-(e * k))) * l⁻¹ + e * x * l⁻¹)
      (by
        show P.powDefined ((d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹) n
        rw [hsa1]
        exact hbb.self_of_nhds) ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add
          _)).const_mul _).continuousAt.eventually
      (lc.nhds _ (by
      show I.lnDefined (c * P.pow ((d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹) n)
      rw [hsa1]
      exact hbc.self_of_nhds))
  have hu4 : ∀ᶠ x in 𝓝 (k + l * t), P.powDefined ((i * l + (-(j * k))) * l⁻¹ + j * x * l⁻¹) m :=
    ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹) m
      have hw := hbd.self_of_nhds
      rw [show i + j * t = (i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hsa2 : (i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹ = i + j * t := by
    field_simp
    grind
  have hu5 : ∀ᶠ x in 𝓝 (k + l * t), I.lnDefined (h * P.pow
    ((i * l + (-(j * k))) * l⁻¹ + j * x * l⁻¹) m) :=
    ((K.hasDerivAt_comp_div (f := fun x => (i * l + (-(j * k))) * l⁻¹ + j * x * l⁻¹)
      (by
        show P.powDefined ((i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹) m
        rw [hsa2]
        exact hbd.self_of_nhds) ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add
          _)).const_mul _).continuousAt.eventually
      (lc.nhds _ (by
      show I.lnDefined (h * P.pow ((i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹) m)
      rw [hsa2]
      exact hbe.self_of_nhds))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => k + l * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹ = d + e * t := by
    field_simp
    grind
  have ha2 : (i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹ = i + j * t := by
    field_simp
    grind
  simp only [ha1, ha2]
  clear hu1 hu2 hu3 hu4 hu5 hba hbb hbc hbd hbe h1
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize I.ln (h * P.pow (i + j * t) m) = ln2 at *
  generalize P.pow (k + l * t) r = W1 at *
  generalize P.pow (d + e * t) n = W2 at *
  generalize P.pow (i + j * t) m = W3 at *
  generalize hz1 : k + l * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : i + j * t = z4 at *
  field_simp

theorem rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real : rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi03_03Rule052TwoFactorsOfLogOfLinearOverXUnevaluated_holds_real : rubi03_03Rule052TwoFactorsOfLogOfLinearOverXUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi03_03Rule052TwoFactorsOfLogOfLinearOverXUnevaluated_holds_complex : rubi03_03Rule052TwoFactorsOfLogOfLinearOverXUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.conditions rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.body rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.result rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "r" = r, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "n" = n, env "p" = p, env "f" = f, env "g" = g, env "h" = h₀, env "i" = i, env "j" = j,
      env "m" = m at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, ⟨H13, H14⟩, H15⟩, H16, H17⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hz1 : x ^ (k2 + 1) = x ^ k2
      * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H12) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + 1) (r := x ^ k2
      * x) (k2 + 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + 1 + -1) (r := x ^ k2) k2 ((L.pow.ne_zero _ _ H12))
      (by ring) (rfl)
  have hp4 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := i + j * x) (e := m + -1) (r := P.pow (i + j * x) m * (i + j
      * x)⁻¹) 1 (-1) H16 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * x) n)) ^ k1) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (rfl)
  have hz2 : (a + b * I.ln (c * P.pow (d + e * x) n)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * x) n)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x) n))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H15) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e * x) n)) ^ k1 * (a + b
      * I.ln (c * P.pow (d + e * x) n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H15))
      (by push_cast; ring) (hz2)
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * x) n)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x) n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H15))
      (by push_cast; ring) (hz2)
  simp only [hp6.2, hp7.2, hp8.2]
  have hn1 : (k2 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨⟨hp2.1, ⟨H13, H14⟩, hp6.1⟩, (L.pow.ne_zero _ _ H16)⟩, ⟨⟨hp2.1, ⟨H13, H14⟩, hp8.1⟩, H16,
      H17⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨⟨⟨⟨hp2.1, ⟨H13, H14⟩, hp6.1⟩, H16, H17⟩, hn2⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H14 rfl, fun _ => FunctionHasDerivativeAt.ln lc H17 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H13)
  have hx2 : P.pow (i + j * x) m ≠ 0 := (L.pow_ne H16)
  have hx3 : a + b * I.ln (c * P.pow (d + e * x) n) ≠ 0 := (L.pow.ne_zero _ _ H15)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx5 : i + j * x ≠ 0 := (L.pow.ne_zero _ _ H16)
  generalize P.pow (d + e * x) n = X1 at *
  generalize P.pow (i + j * x) m = X2 at *
  generalize x ^ k2 = X3 at *
  generalize I.ln (c * X1) = X4 at *
  generalize (a + b * X4) ^ k1 = X5 at *
  generalize I.ln (h₀ * X2) = X6 at *
  generalize eD1 : a + b * X4 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : i + j * x = D3 at *
  generalize eD4 : (k2 : 𝕜) + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.heads rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.heads], fun E _ =>
    rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.heads rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule055XPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitution_holds_complex_integer_exponents : rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitution_holds_real : rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitution_holds_real_integer_exponents : rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents

