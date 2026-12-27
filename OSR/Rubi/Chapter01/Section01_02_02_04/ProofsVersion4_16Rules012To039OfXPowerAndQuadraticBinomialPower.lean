module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules105To109AndUnreleasedRules090To091AndVersion4_16Rules007To043OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting with NeQ[d, 0]; NeQ[e, 0] (numerically checked) -/
def rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.var "p")))) (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "p"))))]
  independent := ["a", "c", "d", "e", "f", "q", "m", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 9011
  description := "rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting with NeQ[d, 0]; NeQ[e, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:12" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#12"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate** with `d ≠ 0` and `e ≠ 0`: the quartic factors as `(d + e x²) (a/d + c x²/e)`. -/
theorem rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.conditions rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.body rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.result rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hdi : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd
  have hei : env "e" * (env "e")⁻¹ = 1 := mul_inv_cancel₀ he
  have hQ : ∀ w : 𝕜, (env "a" + env "c" * w ^ 4) = (env "d" + env "e" * w ^ 2) * (env "a" * (env "d")⁻¹ + env "c" * (env "e")⁻¹ * w ^ 2) := fun w => by
    linear_combination (-w ^ 2 * (env "d")⁻¹ * (env "e")⁻¹) * h1 +
      (env "c" * env "d" * (env "e")⁻¹ * w ^ 2) * hdi +
      (env "a" * env "e" * (env "d")⁻¹ * w ^ 2) * hei - env "a" * hdi - env "c" * w ^ 4 * hei
  rcases hkf : I.toInt? (env "m") with _ | k0
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, Defined, eval, hkf] at h
  rcases hkm : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, Defined, eval, hkp] at h
  have hm : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "q" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.body →
      (k0 < 0 → env "f" ≠ 0 ∧ w ≠ 0) ∧ (k < 0 → (env "d" + env "e" * w ^ 2) ≠ 0) ∧ (q < 0 → (env "a" + env "c" * w ^ 4) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, Defined, eval, hkf, hkm, hkp, Toolkit.toInt_two, toInt_four_eq_some] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h0', h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkf, hkmp, hkp, Toolkit.toInt_neg_one, Toolkit.toInt_two, hd, he]
    refine ⟨⟨h0', fun hkq hD0 => ?_⟩, fun hq hL => h2' hq (by rw [hQ w, hL, mul_zero])⟩
    by_cases hq : q < 0
    · exact h2' hq (by rw [hQ w, hD0, zero_mul])
    · exact h1' (by omega) hD0
  · exact Eventually.of_forall fun w => by simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, eval, hkf, hkm, hkp, hkmp, Toolkit.toInt_neg_one, Toolkit.toInt_two, toInt_four_eq_some]
    have hz : (env "d" + env "e" * t ^ 2) ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases hD0 : (env "d" + env "e" * t ^ 2) = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.2.1 (by omega) hD0
        have hq : 0 ≤ q := by
          by_contra hq
          exact ht.2.2 (by omega) (by rw [hQ t, hD0, zero_mul])
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl hD0
    rw [hQ t, mul_zpow (env "d" + env "e" * t ^ 2) _ q, zpow_add' hz]
    ring

theorem rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.Holds .real :=
  rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.Holds .complex :=
  rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus

/-- `rubi1224r39` with the condition `c ≠ 0`. -/
def rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "q"),
    .gt (.var "q") (.int 0),
    .gt (.var "m") (.int 3)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #39: splitting into two integrals. -/
theorem rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.body
        rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.result
      rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, ho1, ho2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #12: the quartic factors as `(d + e x^2) (a / d + c x^2 / e)`. -/
theorem rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.body
      rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.result rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p"
    = p, env "q" = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨h0, hp, hd, he⟩ := hcs
  obtain ⟨⟨hX, hD⟩, hQ⟩ := hF
  obtain ⟨n, hp⟩ := hp
  obtain rfl := (I.toInt?_eq _ _).1 hp
  have hfac : ∀ x : 𝕜, a + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) := by
    intro x
    field_simp
    linear_combination (-x ^ 2) * h0
  have hDp := hD.mono fun x hx => K.defined_add_int n hx
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (a * d⁻¹ + c * e⁻¹ * x ^ 2) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), K.pow_int, K.pow_int, hfac t, mul_zpow]
  ring

theorem rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_complex : rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_real : rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate]) (by simp)
    rubi01_02_02_04Version4_16Rule012XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_complex : rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_real : rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real.off_all_cuts_real
