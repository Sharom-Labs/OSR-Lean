module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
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

/-- rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction with NeQ[Multiply[c, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked) -/
def rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e")) (.var "g")))))) (.var "x")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.var "g")) (.app2 .add (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 9008
  description := "rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction with NeQ[Multiply[c, Add[p, 1], Add[Power[b, 2], Multiply[-1, 4, a, c]]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:15" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#15"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #15** with `c (p + 1) (b² - 4 a c) ≠ 0`: the classical reduction of `p < -1`. -/
theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "c" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.body →
      (q < 0 → (env "a" + env "b" * w + env "c" * w ^ 2) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, Defined, eval, hkp, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, hkp1, Toolkit.toInt_two]
    exact fun h' => h (by omega)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkp1, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    refine ⟨fun h' => h (by omega), ?_⟩
    simpa using hW'
  · simp only [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t + env "c" * t ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hkp1, Toolkit.toInt_two]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.body =
        (env "d" + env "e" * t) * (env "f" + env "g" * t) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, eval, hkp, Toolkit.toInt_two]
    set u := (env "c" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c"))⁻¹ with hu_def
    have hU : (env "c" * (env "p" + 1) * (env "b" ^ 2 + -1 * 4 * env "a" * env "c")) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.result) =
        fun w => ((env "a"*env "b"*env "e"*env "g" - 2*env "a"*env "c"*env "d"*env "g" - 2*env "a"*env "c"*env "e"*env "f" + env "b"*env "c"*env "d"*env "f") + (-2*env "a"*env "c"*env "e"*env "g" + env "b"^2*env "e"*env "g" - env "b"*env "c"*env "d"*env "g" - env "b"*env "c"*env "e"*env "f" + 2*env "c"^2*env "d"*env "f") * w) * u * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) + ((-1) * (((((env "b" ^ 2 * env "e") * env "g") * (env "p" + 2)) + ((((((-1) * 2) * env "a") * env "c") * env "e") * env "g")) + ((env "c" * ((((2 * env "c") * env "d") * env "f") + (((-1) * env "b") * ((env "e" * env "f") + (env "d" * env "g"))))) * ((2 * env "p") + 3)))) * u * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hkp1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try ring
    rw [hfun, hEF]
    have hA1 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hA0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; done) | (norm_num; ring) | ring | (funext w; simp only [id]; ring) | (funext w; simp only [id])
    have hN : HasDerivAt (fun w => (env "a"*env "b"*env "e"*env "g" - 2*env "a"*env "c"*env "d"*env "g" - 2*env "a"*env "c"*env "e"*env "f" + env "b"*env "c"*env "d"*env "f") + (-2*env "a"*env "c"*env "e"*env "g" + env "b"^2*env "e"*env "g" - env "b"*env "c"*env "d"*env "g" - env "b"*env "c"*env "e"*env "f" + 2*env "c"^2*env "d"*env "f") * w) (-2*env "a"*env "c"*env "e"*env "g" + env "b"^2*env "e"*env "g" - env "b"*env "c"*env "d"*env "g" - env "b"*env "c"*env "e"*env "f" + 2*env "c"^2*env "d"*env "f") t := by
      have := ((hasDerivAt_id' t).const_mul (-2*env "a"*env "c"*env "e"*env "g" + env "b"^2*env "e"*env "g" - env "b"*env "c"*env "d"*env "g" - env "b"*env "c"*env "e"*env "f" + 2*env "c"^2*env "d"*env "f")).const_add (env "a"*env "b"*env "e"*env "g" - 2*env "a"*env "c"*env "d"*env "g" - 2*env "a"*env "c"*env "e"*env "f" + env "b"*env "c"*env "d"*env "f")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    refine (((hN.mul_const u).mul (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hA1) hin)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hA0]
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Y
    clear_value u
    simp only [hp] at hU ⊢
    push_cast
    linear_combination (Y * (env "d" + env "e" * t) * (env "f" + env "g" * t)) * hU

theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #15: raising the exponent of the quadratic. -/
theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g"
    = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, ⟨hc, hp⟩, hd⟩ := hcs
  have hQ0 := hF.self_of_nhds
  have hQn := K.ne_zero _ _ hQ0
  have hQ1 := hF.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_pow_add_one K (f := fun v => a + b * v + c * v ^ 2) hQ0
    (hasDerivAt_trinomial a b c t)).mul (hasDerivAt_line
      (-(2 * a * c * (e * f + d * g) + -(b * (c * d * f + a * e * g))))
      (b ^ 2 * e * g + -(b * c * (e * f + d * g)) + 2 * c * (c * d * f + -(a * e * g)))
      t)).const_mul (c * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹).add
    (hΦ.const_mul (-((b ^ 2 * e * g * (p + 2) + -(2 * a * c * e * g) + c *
      (2 * c * d * f + -(b * (e * f + d * g))) * (2 * p + 3)) *
      (c * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := c * (p + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero hc hp) hd)
  generalize (c * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  linear_combination (-((d + e * t) * (f + g * t) * W)) * hk0

theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction, rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction, rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction, rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction, rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule015TwoLinearsTimesQuadraticPowerReductionNondegenerate_holds_real_integer_exponents
