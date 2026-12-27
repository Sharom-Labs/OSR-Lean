module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.Lemmas.Provenance
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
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

/-- RUBI 1.2.1.3 #24 when c (m + 2 p + 2) ≠ 0 and e ≠ 0 -/
def rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:24"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))))) (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 7260
  description := "RUBI 1.2.1.3 #24 when c (m + 2 p + 2) ≠ 0 and e ≠ 0"
  provenance := Section01_02_01_03Version4_16.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:24" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#24"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #24** with `c (m + 2 p + 2) ≠ 0` and `e ≠ 0`. -/
theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have hW : (env "c" * (env "m" + 2 * env "p" + 2)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have h2 : env "m" * (env "g" * (env "c" * env "d" + -1 * env "b" * env "e") + env "c" * env "e" * env "f") +
      env "e" * (env "p" + 1) * (2 * env "c" * env "f" + -1 * env "b" * env "g") = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "m") (.app2 .add (.app2 .mul (.var "g") (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "f")))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "g"))))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body →
      (k < 0 → (env "d" + env "e" * w) ≠ 0) ∧ (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hDG : ∀ w, (k < 0 → (env "d" + env "e" * w) ≠ 0) → (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
    intro w h1 h2
    have hW' := hW
    simp only [mul_ne_zero_iff] at hW'
    simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨⟨h1, fun h => h2 (by omega)⟩, hW'.1, hW'.2⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result =
        env "g" * (env "d" + env "e" * w) ^ k * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * (env "c" * (env "m" + 2 * env "p" + 2))⁻¹ := by
      intro w
      simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, hkm, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body =
        (env "d" + env "e" * t) ^ k * (env "f" + env "g" * t) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result) =
        fun w => env "g" * (env "d" + env "e" * w) ^ k * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) * (env "c" * (env "m" + 2 * env "p" + 2))⁻¹ from funext hE]
    have hA : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hB : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hB0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have key : (k : 𝕜) * (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) = (k : 𝕜) * (env "d" + env "e" * t) ^ k := by
      rcases em (k = 0) with h0 | h0
      · subst h0; simp
      · have h' : (env "d" + env "e" * t) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases h : k < 0
          · exact Or.inl (ht.1 h)
          · exact Or.inr (by omega)
        rw [show (env "d" + env "e" * t) ^ k = (env "d" + env "e" * t) ^ (k - 1) * (env "d" + env "e" * t) by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hQ : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow k _ hA)
      (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d"))).const_mul (env "g")).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hB) hQ)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.zpow_add_one_of _ _ hB0]
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Y
    generalize (env "d" + env "e" * t) ^ (k - 1) = Z at key ⊢
    generalize (env "d" + env "e" * t) ^ k = X at key ⊢
    simp only [hm, hp] at h2 hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    refine mul_left_cancel₀ (pow_ne_zero 2 he) ?_
    linear_combination (env "g" * env "e" * Y * (env "c" * env "e" * t + env "b" * env "e" - env "c" * env "d")) * key +
      (env "g" * (k : 𝕜) * env "e" * Y * Z) * h1 - (env "e" * X * Y) * h2

theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #24: the closed form when `e` times the linear factor divides the quadratic. -/
theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, h0, hm, ⟨hc, hn⟩, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, ?_⟩
  have h := ((K.hasDerivAt_affine_pow_div hD0).mul (hasDerivAt_pow_add_one K (f := fun v => a + b * v + c * v ^ 2)
    hQ0
    (hasDerivAt_trinomial a b c t))).const_mul (g * (c * (m + 2 * p + 2))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (m + 2 * p + 2))
    (mul_ne_zero hc hn)
  generalize (c * (m + 2 * p + 2))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  simp only [div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  have hX : e ^ 2 * ((a + b * t + c * t ^ 2) * Di) = c * e * t + b * e + -(c * d) := by
    linear_combination Di * h0 + (c * e * t + b * e + -(c * d)) * hDi
  apply mul_left_cancel₀ he
  linear_combination (-(e * (f + g * t) * U * W)) * hk0 - k0 * g * m * U * W * hX + k0 * U * W * hm

theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule024LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting.body rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting.result rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, hq1, -, ⟨k1, rfl⟩, -, H2, H3, H4, H5, H6, H7⟩ := hc
  have hn1 : e ^ 2 ≠ 0 := by
    rw [show e ^ 2 = e ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = d * (b * e - c * d) / e ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k1 : 𝕜)) (r := (d + e
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H3)
      (by ring) (rfl)
  have hn2 : b * e - c * d + c * e * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (b * e - c * d + c * e * x)
        * ((d + e * x) / e ^ 2) by (field_simp; ring), h, zero_mul])
  have hz1 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hb1 : (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) ^ k1 = (d + e * x) ^ k1 * (b
      * e - c * d + c * e * x) ^ k1 * ((e ^ k1) ^ 2)⁻¹ := by
    rw [show d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2 = (d + e * x) * (b * e - c * d + c
        * e * x) * e ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, ← zpow_mul e,
        show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz1]
  have hp4 := L.shift (v := d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) (e := (k1 : 𝕜) + p) (r := P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c
      * x ^ 2) p * ((d + e * x) ^ k1 * (b * e - c * d + c * e * x) ^ k1
      * ((e ^ k1) ^ 2)⁻¹)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hn3 : d * (b * e - c * d) / e ^ 2 * e + c * d * x ≠ 0 := by
    rw [show d * (b * e - c * d) / e ^ 2 * e + c * d * x = (d * (b * e - c * d + c * e
        * x)) / (e) by (field_simp)]
    exact div_ne_zero (mul_ne_zero (H2) (hn2)) (H3)
  have hz2 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := d * (b * e - c * d) / e ^ 2 * e + c * d
      * x) (e := (k1 : 𝕜)) (r := d ^ k1 * (b * e - c * d + c * e * x) ^ k1 * (e ^ k1)⁻¹) k1 (hn3)
      (by ring) (by
      rw [show d * (b * e - c * d) / e ^ 2 * e + c * d * x = d * (b * e - c * d + c * e * x)
          * e ^ (-1 : ℤ) by (field_simp), mul_zpow, mul_zpow, ← zpow_mul e,
          show (-1 : ℤ) * k1 = -k1 by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp4.1, hp5.1,
      mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H2)) ((zpow_ne_zero k1 hn2))) (inv_ne_zero ((zpow_ne_zero k1 H3)))⟩, ⟨hp2.1, hp3.1⟩, ?_⟩
  have hx1 : (b * e - c * d + c * e * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn2)
  have hx2 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  generalize P.pow (d * (b * e - c * d) / e ^ 2 + b * x + c * x ^ 2) p = X1 at *
  generalize (d + e * x) ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  generalize (b * e - c * d + c * e * x) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule022LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting.conditions rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting.body rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting.result rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq, -, -, -, rfl, -, hd, he, ha, hc0⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 := L.pow.ne_zero _ _ h1
  have h4 := L.pow.ne_zero _ _ h2
  have e1 : (d + e * x) * (a * e + c * d * x) = d * e * (a + c
      * x ^ 2) := by linear_combination x * hq
  have h5 : a * e + c * d * x ≠ 0 :=
    right_ne_zero_of_mul (e1 ▸ mul_ne_zero (mul_ne_zero hd he) h4)
  have hm : (-1 : 𝕜) = ((-1 : ℤ) : 𝕜) := by push_cast; rfl
  have p1 := L.pow_eq_of_zpow_eq (-1) h3 hm rfl
  have p2 := L.pow_eq_of_zpow_eq (-1) h5 hm rfl
  have p3 := L.pow_eq_of_zpow_eq (-1) hd hm rfl
  have p4 := L.pow_eq_of_zpow_eq (-1) he hm rfl
  have p5 := L.shift (e := -1 + p) 1 (-1) h2 rfl (by push_cast; ring) rfl
  refine ⟨⟨p5.1, p2.1, L.pow_ne p2.1⟩, ⟨p3.1, p4.1⟩, ?_⟩
  rw [p1.2, p2.2, p3.2, p4.2, p5.2, zpow_one]
  simp only [zpow_neg_one, inv_inv]
  generalize P.pow (a + c * x ^ 2) p = X at *
  generalize eA : d + e * x = A at *
  generalize eB : a + c * x ^ 2 = B at *
  field_simp
  linear_combination X * x * e1

theorem rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting_holds_real : rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting.HoldsForAllExponents .real := rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting_holds_complex : rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Version4_16Rule023XTimesQuadraticBinomialPowerOverLinearRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
