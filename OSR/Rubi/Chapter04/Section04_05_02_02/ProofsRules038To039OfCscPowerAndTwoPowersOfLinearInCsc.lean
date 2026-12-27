module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

theorem rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_off_all_cuts : rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_complex : rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int 0))]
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
    rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting_holds_real : rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate) rfl [(.ne (.pow (.var "g") (.app2 .add (.var "m") (.var "n"))) (.int 0))]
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
    rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingNondegenerate_holds_real.off_all_cuts_real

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
