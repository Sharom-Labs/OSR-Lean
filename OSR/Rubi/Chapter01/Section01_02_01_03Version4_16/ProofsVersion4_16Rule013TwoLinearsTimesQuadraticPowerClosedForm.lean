module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.3 #13 when 2 c^2 (p + 1) (2 p + 3) ≠ 0 -/
def rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 1))) (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 0)]
  priority := 7220
  description := "RUBI 1.2.1.3 #13 when 2 c^2 (p + 1) (2 p + 3) ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:13" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#13"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #13** with `2 c² (p + 1) (2 p + 3) ≠ 0`. -/
theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.body rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have hW : (2 * env "c" ^ 2 * (env "p" + 1) * (2 * env "p" + 3)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have h1 : env "b" ^ 2 * env "e" * env "g" * (env "p" + 2) + -1 * 2 * env "a" * env "c" * env "e" * env "g" +
      env "c" * (2 * env "c" * env "d" * env "f" + -1 * env "b" * (env "e" * env "f" + env "d" * env "g")) *
        (2 * env "p" + 3) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.body ↔ (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) := by
    intro w
    simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkp, Toolkit.toInt_two]
  have hDG : ∀ w, (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) → Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.result := by
    intro w h
    have hW' := hW
    simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq] at hW'
    simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨fun h' => h (by omega), ⟨⟨hW'.1.1.1, fun hc0 => hW'.1.1.2 (by rw [hc0]; ring)⟩,
      hW'.1.2⟩, hW'.2⟩
  have ht := (hD t).1 hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w ((hD w).1 hw)
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.result =
        -1 * ((env "b" * env "e" * env "g" * (env "p" + 2) + -1 * env "c" * (env "e" * env "f" + env "d" * env "g") * (2 * env "p" + 3)) + (-1 * 2 * env "c" * env "e" * env "g" * (env "p" + 1)) * w) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * (2 * env "c" ^ 2 * (env "p" + 1) * (2 * env "p" + 3))⁻¹ := by
      intro w
      simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, eval, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.body =
        (env "d" + env "e" * t) * (env "f" + env "g" * t) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, eval, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.result) =
        fun w => -1 * ((env "b" * env "e" * env "g" * (env "p" + 2) + -1 * env "c" * (env "e" * env "f" + env "d" * env "g") * (2 * env "p" + 3)) + (-1 * 2 * env "c" * env "e" * env "g" * (env "p" + 1)) * w) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * (2 * env "c" ^ 2 * (env "p" + 1) * (2 * env "p" + 3))⁻¹ from funext hE]
    have hu : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hu0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hQ : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine (((((hasDerivAt_id' t).const_mul (-1 * 2 * env "c" * env "e" * env "g" * (env "p" + 1))).const_add (env "b" * env "e" * env "g" * (env "p" + 2) + -1 * env "c" * (env "e" * env "f" + env "d" * env "g") * (2 * env "p" + 3))).const_mul (-1)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu) hQ)).mul_const _ |>.congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Y
    simp only [hp] at h1 hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    linear_combination (-(Y * ((q : 𝕜) + 1))) * h1

theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #13: two linear factors times a power of a quadratic, closed form. -/
theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.body rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, -, ⟨hc, hp⟩, hp3⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := ((hasDerivAt_pow_add_one K (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t)).mul (hasDerivAt_line
      (-(b * e * g * (p + 2) + -(c * (e * f + d * g) * (2 * p + 3)))) (2 * c * e * g * (p + 1))
      t)).const_mul (2 * c ^ 2 * (p + 1) * (2 * p + 3))⁻¹
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * c ^ 2 * (p + 1) * (2 * p + 3))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hp) hp3)
  generalize (2 * c ^ 2 * (p + 1) * (2 * p + 3))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0 + k0 * (p + 1) * W * h0

theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule013TwoLinearsTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
