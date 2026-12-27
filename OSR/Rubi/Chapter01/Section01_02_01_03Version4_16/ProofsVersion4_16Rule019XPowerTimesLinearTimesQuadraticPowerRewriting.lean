module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01.Lemmas
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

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

/-- RUBI 1.2.1.3 #19 when e^p ≠ 0 -/
def rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "x")) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "e") (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "p"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))) (.var "p"))))]
  independent := ["b", "c", "e", "f", "g", "m", "p"]
  conditions := [.int (.var "p"),
    .ne (.pow (.var "e") (.var "p")) (.int 0)]
  priority := 7403
  description := "RUBI 1.2.1.3 #19 when e^p ≠ 0"
  provenance := Section01_02_01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:19" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#19"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.3 #19** with `eᵖ ≠ 0`. -/
theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hc t hF
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkmp : I.toInt? (env "m" + env "p") = some (k + q) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hp]; push_cast; ring)
  have hep : env "e" ^ q ≠ 0 := by
    have h := hc (.ne (.pow (.var "e") (.var "p")) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, hkp] at h
    exact h.2
  have he0 : q ≠ 0 → env "e" ≠ 0 := fun hq he => hep (by rw [he, zero_zpow q hq])
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body →
      (k < 0 → env "e" * w ≠ 0) ∧ (q < 0 → env "b" * w + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    exact ⟨fun hk => mul_ne_zero (h.1 hk).1 (h.1 hk).2, h.2⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hD w hw
    simp [Defined, eval, hkmp, hkp]
    refine ⟨fun hkq => ?_, fun hq hb => h2 hq (by
      rw [show env "b" * w + env "c" * w ^ 2 = w * (env "b" + env "c" * w) by ring, hb, mul_zero])⟩
    by_cases hq : q < 0
    · have hw : w ≠ 0 := fun hw => h2 hq (by rw [hw]; ring)
      exact ⟨he0 (by omega), hw⟩
    · have := h1 (by omega)
      exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, hkp, Toolkit.toInt_neg_one]
      exact ⟨fun hq => he0 (by omega), hep⟩
  · simp only [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result) =
        fun w => 1 * (env "e" ^ q)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, eval, assignmentWithIntegralValues, hkp, Toolkit.toInt_neg_one]
    rw [hfun]
    refine (hΦ.const_mul _).congr_deriv ?_
    simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, eval, hkm, hkp, hkmp, Toolkit.toInt_two]
    have hzp : env "e" * t ≠ 0 ∨ k + q ≠ 0 ∨ k = 0 ∧ q = 0 := by
      by_cases het : env "e" * t = 0
      · have hk : 0 ≤ k := by
          by_contra hk
          exact ht.1 (by omega) het
        have hq : 0 ≤ q := by
          by_contra hq
          have hw : t ≠ 0 := fun hw => ht.2 (by omega) (by rw [hw]; ring)
          exact mul_ne_zero (he0 (by omega)) hw het
        by_cases hkq : k + q = 0
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inl hkq)
      · exact Or.inl het
    rw [zpow_add' hzp, mul_zpow (env "e") t q,
      show env "b" * t + env "c" * t ^ 2 = t * (env "b" + env "c" * t) by ring, mul_zpow t _ q,
      inv_mul_eq_iff_eq_mul₀ hep]
    ring

theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.Holds .real :=
  rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.Holds .complex :=
  rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #19: the quadratic factors as `(e x) (b + c x) / e`. -/
theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.body rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.result
      rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, hep, hep0⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, rfl⟩ := exists_eq_intCast_of_toInt? hp
  have hfac : ∀ x : 𝕜, b * x + c * x ^ 2 = x * (b + c * x) := fun x => by ring
  have hDp := hD.mono fun x hx => K.defined_add_int n hx
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (b + c * x) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  refine ⟨⟨hDp, hY⟩, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  convert hΦ.const_mul (P.pow e n)⁻¹ using 1
  rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), hfac t]
  simp only [K.pow_int] at hep0 ⊢
  rw [mul_zpow, mul_zpow]
  field_simp

theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.complex] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.complex] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate) rfl [(.ne (.pow (.var "e") (.var "p")) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting, rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      have h2 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting])
      obtain ⟨-, n0, h0⟩ := h0
      replace h0 := (intValue?_eq_some_iff _ _).1 h0
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h0, FieldInterpretation.real] at h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate_holds_real_integer_exponents
