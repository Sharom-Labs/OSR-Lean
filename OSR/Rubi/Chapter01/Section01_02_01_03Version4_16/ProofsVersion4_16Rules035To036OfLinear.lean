module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules027To054OfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansion with NeQ[c, 0] (numerically checked) -/
def rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))))),
    ("I2", (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "c", "f", "g", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "g") (.int 2))) (.app2 .mul (.pow (.var "f") (.int 2)) (.var "c"))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9009
  description := "rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansion with NeQ[c, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:35" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#35"

/-- rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting with NeQ[f, 0]; NeQ[g, 0] (numerically checked) -/
def rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:36"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "g") (.int (-1)))) (.var "x"))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0)]
  priority := 9112
  description := "rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewriting with NeQ[f, 0]; NeQ[g, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:36" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#36"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #35** with `c ≠ 0`: `x² = (a + c x²)/c - a/c`. -/
theorem rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.conditions rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.body rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.result rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.body → (q < 0 → (env "a" + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate, Defined, eval, hkp, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, hkp1, Toolkit.toInt_two]
      exact fun h' => h (by omega)
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, hkp, Toolkit.toInt_two]
      exact h
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hc0]
  · simp only [rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" + env "g" * t) * (env "a" + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ1 using 1
      simp [eval, hkp1, Toolkit.toInt_two]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" + env "g" * t) * (env "a" + env "c" * t ^ 2) ^ q) t := by
      convert hΦ2 using 1
      simp [eval, hkp, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.body =
        t ^ 2 * (env "f" + env "g" * t) * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate, eval, hkp, Toolkit.toInt_two]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.result) =
        fun w => 1 * (env "c")⁻¹ * Φ "I1" w + -1 * env "a" * (env "c")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
    rw [hfun, hEF]
    have hu0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    rw [Toolkit.zpow_add_one_of _ _ hu0]
    have hci : env "c" * (env "c")⁻¹ = 1 := mul_inv_cancel₀ hc0
    linear_combination ((env "f" + env "g" * t) * (env "a" + env "c" * t ^ 2) ^ q * t ^ 2) * hci

theorem rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #36** with `f ≠ 0` and `g ≠ 0`: `a + b x + c x² = (f + g x) (a/f + c x/g)`. -/
theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg : env "g" ≠ 0 := by
    have h := hc (.ne (.var "g") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "f" ^ 2 - env "b" * env "f" * env "g" + env "a" * env "g" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at h
    linear_combination h
  have hfi : env "f" * (env "f")⁻¹ = 1 := mul_inv_cancel₀ hf
  have hgi : env "g" * (env "g")⁻¹ = 1 := mul_inv_cancel₀ hg
  have hQ : ∀ w : 𝕜, env "a" + env "b" * w + env "c" * w ^ 2 = (env "f" + env "g" * w) * (env "a" * (env "f")⁻¹ + env "c" * (env "g")⁻¹ * w) := fun w => by
    linear_combination (-w * (env "f")⁻¹ * (env "g")⁻¹) * h1 +
      (-env "a" + w * env "c" * env "f" * (env "g")⁻¹ - env "b" * w) * hfi +
      (-env "c" * w ^ 2 + w * env "a" * env "g" * (env "f")⁻¹ - env "b" * w * env "f" * (env "f")⁻¹) * hgi
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkm, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body →
      (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hR : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body →
      (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q + 1 < 0 → (env "f" + env "g" * w) ≠ 0) ∧
        (q < 0 → (env "a" * (env "f")⁻¹ + env "c" * (env "g")⁻¹ * w) ≠ 0) := by
    intro w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    exact ⟨h1', fun hq hF0 => h2' (by omega) (by rw [hQ w, hF0, zero_mul]),
      fun hq hQ0 => h2' hq (by rw [hQ w, hQ0, mul_zero])⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hr1, hr2, hr3⟩ := hR w hw
    simp [Defined, eval, hkm, hkp, hkp1, Toolkit.toInt_neg_one, hf, hg]
    first | exact ⟨⟨hr1, hr2⟩, hr3⟩ | exact ⟨hr1, hr2, hr3⟩ | tauto
  · exact Eventually.of_forall fun w => by simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have hz : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ q := by
      by_cases hq : q < 0
      · exact Or.inl fun hF0 => ht.2 hq (by rw [hQ t, hF0, zero_mul])
      · exact Or.inr (by omega)
    have e1 : (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = (env "f" + env "g" * t) ^ q * (env "a" * (env "f")⁻¹ + env "c" * (env "g")⁻¹ * t) ^ q := by
      rw [hQ t, mul_zpow]
    have e2 : (env "f" + env "g" * t) ^ (q + 1) = (env "f" + env "g" * t) ^ q * (env "f" + env "g" * t) := Toolkit.zpow_add_one_of _ _ hz
    simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, eval, hkm, hkp, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [e2]
    linear_combination (-((env "d" + env "e" * t) ^ k * (env "f" + env "g" * t))) * e1

theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #35: `x^2` as a multiple of the quadratic and a constant. -/
theorem rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.body rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.result
      rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hc⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul c⁻¹).add (h2.const_mul (-(a * c⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk := mul_inv_cancel₀ hc
  linear_combination (-(t ^ 2 * (f + g * t) * P.pow (a + c * t ^ 2) p)) * hk

theorem rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_off_all_cuts : rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- #36: the quadratic factors as `(f + g x) (a / f + c x / g)`. -/
theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result
      rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hp, hf, hg⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, rfl⟩ := exists_eq_intCast_of_toInt? hp
  have hfac : ∀ x : 𝕜, a + b * x + c * x ^ 2 = (f + g * x) * (a * f⁻¹ + c * g⁻¹ * x) := by
    intro x
    field_simp
    linear_combination (-x) * h0
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * f⁻¹ + c * g⁻¹ * x) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  have hL : ∀ᶠ x in 𝓝 t, f + g * x ≠ 0 := hQ.mono fun x hx =>
    left_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx)
  have hLp : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (n + 1) := hL.mono fun x hx => by
    exact_mod_cast K.int_defined _ (n + 1) hx
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_add_one _ hL.self_of_nhds, K.pow_int, K.pow_int, K.pow_int, hfac t, mul_zpow]
  ring

theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansion, rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansion_holds_complex : rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansion, rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real : rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansion, rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansion_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate) rfl []
    (by simp [rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansion, rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate]) (by simp)
    rubi01_02_01_03Version4_16Rule035XSquaredTimesLinearTimesQuadraticBinomialPowerExpansionNondegenerate_holds_real_integer_exponents
