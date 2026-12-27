module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules001To027WithPowersOfQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.QuadraticPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting with NeQ[a, 0]; NeQ[c, 0] (numerically checked) -/
def rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "m")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "h")) (.var "x")) (.pow (.var "c") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "m") (.var "p")))))]
  independent := ["a", "b", "c", "d", "f", "g", "h", "p", "m"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9024
  description := "rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting with NeQ[a, 0]; NeQ[c, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:7" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#7"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.6 #7** with `a ≠ 0` and `c ≠ 0`: `(g + h x) (d + f x^2)` is `(d g/a + f h x/c) (a + b x + c x^2)`. -/
theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.result rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "a"*env "h"^2 - env "b"*env "g"*env "h" + env "c"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g")) (.var "h"))) (.app2 .mul (.var "a") (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have h2 : env "a"^2*env "f"*env "h"^2 + env "c"^2*env "d"*env "g"^2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.pow (.var "g") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.pow (.var "h") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hai : env "a" * (env "a")⁻¹ = 1 := mul_inv_cancel₀ ha
  have hci : env "c" * (env "c")⁻¹ = 1 := mul_inv_cancel₀ hc0
  have hQ : ∀ w : 𝕜, (env "g" + env "h"*w) * (env "d" + env "f"*w^2) = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "b"*w + env "c"*w^2) := fun w => by
    by_cases hh : env "h" = 0
    · have hg2 : env "c" * env "g" ^ 2 = 0 := by rw [hh] at h1; linear_combination h1
      have hg : env "g" = 0 := by simpa [hc0] using hg2
      rw [hh, hg]; ring
    · have hK : env "a" * env "c" * (env "a" * env "h" ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha hc0) (mul_ne_zero ha (pow_ne_zero 2 hh))
      have hE : env "a" * env "c" * (env "a" * env "h" ^ 2) * ((env "g" + env "h"*w) * (env "d" + env "f"*w^2) - (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) * (env "a" + env "b"*w + env "c"*w^2)) = 0 := by
        linear_combination (env "a"*env "c"*env "d"*env "h"*w - env "c"^2*env "d"*env "g"*w^2) * h1 + (-env "a"*env "h"*w + w^2*(-env "b"*env "h" + env "c"*env "g")) * h2 + (-env "a"*env "c"*env "d"*env "g"*env "h"^2*(env "a" + env "b"*w + env "c"*w^2)) * hai + (-env "a"^2*env "f"*env "h"^3*w*(env "a" + env "b"*w + env "c"*w^2)) * hci
      exact sub_eq_zero.1 ((mul_eq_zero.1 hE).resolve_left hK)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "m" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body →
      (k < 0 → (env "g" + env "h"*w) ≠ 0) ∧ (q < 0 → (env "a" + env "b"*w + env "c"*w^2) ≠ 0) ∧ (k < 0 → (env "d" + env "f"*w^2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body →
      (k < 0 → (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * w * (env "c")⁻¹) ≠ 0) ∧ (k + q < 0 → (env "a" + env "b"*w + env "c"*w^2) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    refine ⟨fun hk hQ0 => mul_ne_zero (h1' hk) (h3' hk) (by rw [hQ w, hQ0, zero_mul]), fun hkq hA0 => ?_⟩
    by_cases hq : q < 0
    · exact h2' hq hA0
    · exact mul_ne_zero (h1' (by omega)) (h3' (by omega)) (by rw [hQ w, hA0, mul_zero])
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2⟩ := hR w hw
    simp [Defined, eval, hkm, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two, ha, hc0]
    first | exact ⟨hr1, hr2⟩ | exact ⟨hr2, hr1⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "a" + env "b"*t + env "c"*t^2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hA0 : (env "a" + env "b"*t + env "c"*t^2) = 0
      · have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.1 (by omega) hA0
        have hk : 0 ≤ k := by
          by_contra hk
          exact mul_ne_zero (ht.1 (by omega)) (ht.2.2 (by omega)) (by rw [hQ t, hA0, mul_zero])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hA0
    have e1 : (env "g" + env "h"*t) ^ k * (env "d" + env "f"*t^2) ^ k = (env "d" * env "g" * (env "a")⁻¹ + env "f" * env "h" * t * (env "c")⁻¹) ^ k * (env "a" + env "b"*t + env "c"*t^2) ^ k := by
      rw [← mul_zpow, ← mul_zpow, hQ t]
    have e2 : (env "a" + env "b"*t + env "c"*t^2) ^ (k + q) = (env "a" + env "b"*t + env "c"*t^2) ^ k * (env "a" + env "b"*t + env "c"*t^2) ^ q := zpow_add' hz
    simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, eval, hkm, hkp, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [e2]
    linear_combination (-(env "a" + env "b"*t + env "c"*t^2) ^ q) * e1

theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .real :=
  rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.Holds .complex :=
  rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #7: for an integer `m`, the factor `(g + h x)^m` joins the two quadratic powers. -/
theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.conditions
      rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.body
      rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.result rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, ⟨k, hk⟩, ha, hc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hL, hA⟩, hD⟩ := hF
  have hs (x : 𝕜) (h₁ : P.powDefined (g + h * x) k) (h₂ : P.powDefined (d + f * x ^ 2) k)
      (h₃ : P.powDefined (a + b * x + c * x ^ 2) p) :=
    Toolkit.pow_mul_pow_transfer_between_factors K (n := d * g * a⁻¹ + f * h * x * c⁻¹) (by
      linear_combination Toolkit.linear_mul_quadratic_eq_scaled_product (a := a) (b := b) (c := c) (d := d) (e := 0) (f := f) ha hc
        (by linear_combination h1) (by linear_combination h2) (K.ne_zero _ _ h₁)) h₁ h₂ h₃
  have hS := (hL.and (hD.and hA)).mono fun x h => hs x h.1 h.2.1 h.2.2
  refine ⟨⟨⟨⟨Or.inl ha, Or.inl hc⟩, hS.mono fun x h => h.1⟩, hS.mono fun x h => h.2.1⟩,
    fun Φ h₁ => ?_⟩
  convert h₁ using 1
  rw [hS.self_of_nhds.2.2]
  ring

theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_05Rule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents
