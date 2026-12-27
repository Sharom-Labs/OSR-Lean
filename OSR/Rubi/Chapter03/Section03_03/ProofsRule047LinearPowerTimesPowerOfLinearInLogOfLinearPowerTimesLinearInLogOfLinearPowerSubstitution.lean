module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules042To057OfTwoFactorsOfLinearInLogOfLinear
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.LinearSubstitution
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:37"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x"))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))) (.var "m")))))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "k") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "j"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "j") (.var "x")) (.pow (.var "e") (.int (-1))))) (.var "m"))))))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "n", "p", "r", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "l"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19646
  description := "RUBI 3.3 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:37" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#37"

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- RUBI rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate: `x ↦ d + e x`, up to identities on 2 subterms. -/
theorem rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.result rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals
      rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions, k.Holds I env) → env "e" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "e") (.int 0)) (by simp [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.body (rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals.head!.2) (c := "d") (d := "e")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have hzd : env "d" ≠ 0 := by
        simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate])
      have hr0 := hcs (.eq (.app2 .add (.app2 .mul (.var "e") (.var "k")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "l"))) (.int 0)) (by simp [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate])
      simp [Condition.Holds, Defined, eval] at hr0
      have e1 : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "k") (.app2 .mul (.var "l") (.var "x")))), ("y2", (.app2 .add (.var "i") (.app2 .mul (.var "j") (.var "x"))))] ((.app2 .mul (.app2 .mul (.pow (.var "y1") (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.var "y2") (.var "m")))))))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "d" "e")] (rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .mul (.app2 .mul (.var "k") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.var "d") (.int (-1))))), ("y2", (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "i")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "j"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "j") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.var "e") (.int (-1))))))] ((.app2 .mul (.app2 .mul (.pow (.var "y1") (.var "r")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app1 .ln (.app2 .mul (.var "h") (.pow (.var "y2") (.var "m")))))))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil))
        · simp [eval, Function.update, hm1]
          field_simp
          linear_combination (-w) * hr0
        · simp [eval, Function.update, hm1]
          field_simp
          first
          | ring
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp [Defined, eval, hm1, hd, hzd])

theorem rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .real := rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .complex := rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.3 #37: rewriting as another integral. -/
theorem rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions
      rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.result
      rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "l" = l, env "m" = m, env
    "n" = n, env "p" = p, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := lc.ln_ne _ hbf.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (k * x * d⁻¹) r :=
    (((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (k * (d + e * t) * d⁻¹) r
      have hw := hba.self_of_nhds
      rw [show k + l * t = k * (d + e * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined x n :=
    K.defined_nhds _ _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (c * P.pow x n) :=
    ((K.hasDerivAt_comp_div (f := fun x => x) hbb.self_of_nhds (hasDerivAt_id' (d + e * t))).const_mul
      _).continuousAt.eventually
      (lc.nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (a + b * I.ln (c * P.pow x n)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * P.pow x n) (lc.ln _ hbc.self_of_nhds)
      ((K.hasDerivAt_comp_div (f := fun x => x) hbb.self_of_nhds
      (hasDerivAt_id' (d + e * t))).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu5 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined ((e * i + (-(d * j))) * e⁻¹ + j * x * e⁻¹) m :=
    ((((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹) m
      have hw := hbe.self_of_nhds
      rw [show i + j * t = (e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hsa1 : (e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹ = i + j * t := by
    field_simp
    grind
  have hu6 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (h * P.pow
    ((e * i + (-(d * j))) * e⁻¹ + j * x * e⁻¹) m) :=
    ((K.hasDerivAt_comp_div (f := fun x => (e * i + (-(d * j))) * e⁻¹ + j * x * e⁻¹)
      (by
        show P.powDefined ((e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹) m
        rw [hsa1]
        exact hbe.self_of_nhds) ((((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).const_add
          _)).const_mul _).continuousAt.eventually
      (lc.nhds _ (by
      show I.lnDefined (h * P.pow ((e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹) m)
      rw [hsa1]
      exact hbf.self_of_nhds))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => d + e * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : k * (d + e * t) * d⁻¹ = k + l * t := by
    field_simp
    grind
  have ha2 : (e * i + (-(d * j))) * e⁻¹ + j * (d + e * t) * e⁻¹ = i + j * t := by
    field_simp
    grind
  simp only [ha1, ha2]
  clear hu1 hu2 hu3 hu4 hu5 hu6 hba hbb hbc hbd hbe hbf h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize I.ln (h * P.pow (i + j * t) m) = ln2 at *
  generalize P.pow (k + l * t) r = W2 at *
  generalize P.pow (d + e * t) n = W3 at *
  generalize P.pow (i + j * t) m = W4 at *
  generalize hz1 : k + l * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hz5 : i + j * t = z5 at *
  field_simp

theorem rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution_holds_complex_integer_exponents : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution, rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution_holds_real : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution, rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution_holds_real_integer_exponents : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution, rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents
