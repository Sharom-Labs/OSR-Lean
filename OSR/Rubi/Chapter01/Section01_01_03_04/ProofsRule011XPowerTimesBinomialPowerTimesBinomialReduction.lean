module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_04.Lemmas.ReductionConditions
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsVersion4_16Rules029To051OfXPower
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.ProportionalFactors

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "d") (.pow (.pow (.var "e") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1)) (.int 0),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .or (.gt (.var "n") (.int 0)) (.gt (.int 0) (.var "n")),
    .or (.gt (.var "n") (.int 0)) (.gt (.app2 .add (.var "m") (.var "n")) (.int (-1))),
    .or (.gt (.int (-1)) (.var "m")) (.gt (.int 0) (.var "n")),
    .or (.gt (.int (-1)) (.var "m")) (.gt (.app2 .add (.var "m") (.var "n")) (.int (-1))),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18661
  description := "RUBI 1.1.3.4 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:16" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#16"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- A derived rule preserving the expressions and matching constraints. -/
def rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder : CalculusRule :=
  { rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate with
    id := "integration.rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder"
    conditions := [Section01_01_03_04.conditionAETimesMPlusOneNonzero, Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero]
    description := "Order-free generalization of RUBI 1.1.3.4 #16" }

/-- The strengthened rule's conditions imply both derived conditions. -/
theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder_conditions_imply_conditions_without_order (I : FieldInterpretation K) (env : String → K)
    (h : ∀ c ∈ rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.conditions, c.Holds I env) :
    ∀ c ∈ rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.conditions, c.Holds I env := by
  intro c hc
  simp only [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h Section01_01_03_04.conditionAETimesMPlusOneNonzero (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Section01_01_03_04.conditionAETimesMPlusOneNonzero])
  · exact h Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero])

/-- RUBI 1.1.3.4 #16 with nonzero denominator. -/
theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_mem_denominator_and_exponent_conditions (I : FieldInterpretation K) (cs : List Condition)
    (hdmem : Section01_01_03_04.conditionAETimesMPlusOneNonzero ∈ cs)
    (hemem : Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero ∈ cs) :
    ReductionHolds I "x" cs rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hd : env "a" * env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc Section01_01_03_04.conditionAETimesMPlusOneNonzero hdmem
    simpa [Section01_01_03_04.conditionAETimesMPlusOneNonzero, Condition.Holds, Defined, eval] using h
  have he : env "e" ≠ 0 := by
    intro h
    apply hd
    rw [h]
    ring
  have hexp : env "m" + env "n" * (env "p" + 1) + 1 = 0 := by
    have h := hc Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero hemem
    simpa [Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero, Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (m : K) := (I.toInt?_eq _ _).1 hkm
  have hn : env "n" = (n : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : K) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (m + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkmn : I.toInt? (env "m" + env "n") = some (m + n) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hen : env "e" ^ n ≠ 0 := zpow_ne_zero _ he
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body →
      (m < 0 → w ≠ 0) ∧ (n < 0 → w ≠ 0) ∧
      (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkm, hkn, hkp] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hm0, hn0, hp0⟩ := hD w hw
    simp [Defined, eval, hkmn, hkn, hkp, he]
    exact ⟨fun h => by by_cases hn : n < 0 <;> first | exact hn0 hn | exact hm0 (by omega),
      hn0, hp0⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hm0, hn0, hp0⟩ := hD w hw
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkm1, hkn, hkp1, Toolkit.toInt_neg_one, hd, he, hen]
    exact ⟨fun h => hm0 (by omega), hn0, fun h => hp0 (by omega)⟩
  · simp only [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hE : ∀ w, eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result =
      env "c" * (env "e" * w) ^ (m + 1) * (env "a" + env "b" * w ^ n) ^ (p + 1) *
        (env "a" * env "e" * (env "m" + 1))⁻¹ + env "d" * (env "e" ^ n)⁻¹ * Φ "I1" w := by
      intro w
      simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, eval, assignmentWithIntegralValues, hkm1, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body =
      (env "e" * t) ^ m * (env "a" + env "b" * t ^ n) ^ p *
        (env "c" + env "d" * t ^ n) := by
      simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, eval, hkm, hkn, hkp]
    rw [hEF, show (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w)
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result) = fun w =>
      env "c" * (env "e" * w) ^ (m + 1) * (env "a" + env "b" * w ^ n) ^ (p + 1) *
        (env "a" * env "e" * (env "m" + 1))⁻¹ + env "d" * (env "e" ^ n)⁻¹ * Φ "I1" w from funext hE]
    have hI : HasDerivAt (Φ "I1")
      ((env "e" * t) ^ (m + n) * (env "a" + env "b" * t ^ n) ^ p) t := by
      simpa [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, eval, hkmn, hkn, hkp] using hΦ
    have he0 : env "e" * t ≠ 0 ∨ 0 ≤ m := by
      by_cases h : m < 0
      · exact Or.inl (mul_ne_zero he (ht.1 h))
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (ht.2.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2.2 h)
      · exact Or.inr (by omega)
    have he1 : env "e" * t ≠ 0 ∨ 0 ≤ m + 1 := he0.imp_right (by omega)
    have hu1 : env "a" + env "b" * t ^ n ≠ 0 ∨ 0 ≤ p + 1 := hu.imp_right (by omega)
    have hkey : (n : K) * t ^ (n - 1) * t = (n : K) * t ^ n := by
      rcases em (n = 0) with hn0 | hn0
      · subst hn0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ n - 1 := by
          by_cases hn' : n < 0
          · exact Or.inl (ht.2.1 hn')
          · exact Or.inr (by omega)
        rw [show t ^ n = t ^ (n - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hscale : (env "e" * t) ^ (m + n) * (env "e" ^ n)⁻¹ =
        (env "e" * t) ^ m * t ^ n := by
      rw [mul_zpow, mul_zpow, zpow_add₀ he]
      by_cases ht0 : t = 0
      · have hm0 : 0 ≤ m := by by_contra h; exact ht.1 (by omega) ht0
        have hn0 : 0 ≤ n := by by_contra h; exact ht.2.1 (by omega) ht0
        lift m to ℕ using hm0
        lift n to ℕ using hn0
        rw [← Int.natCast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
        field_simp
        simp only [zpow_natCast]
      · rw [zpow_add₀ ht0]
        field_simp
    have hI' : HasDerivAt (fun w => env "d" * (env "e" ^ n)⁻¹ * Φ "I1" w)
        (env "d" * ((env "e" * t) ^ m * t ^ n) * (env "a" + env "b" * t ^ n) ^ p) t := by
      convert hI.const_mul (env "d" * (env "e" ^ n)⁻¹) using 1
      rw [← hscale]
      ring
    have hU := ((hasDerivAt_zpow n t hx).const_mul (env "b")).const_add (env "a")
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ he1)
      ((hasDerivAt_id' t).const_mul (env "e"))).const_mul (env "c")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hu1) hU)).mul_const _).add
      hI').congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ he0, Toolkit.zpow_add_one_of _ _ hu]
    generalize (env "e" * t) ^ m = E
    generalize (env "a" + env "b" * t ^ n) ^ p = U
    generalize t ^ (n - 1) = R at hkey ⊢
    generalize t ^ n = T at hkey ⊢
    rw [hm, hn, hp] at hexp
    rw [hm] at hd ⊢
    push_cast at hd hexp ⊢
    rw [← eq_sub_iff_add_eq]
    rw [mul_inv_eq_iff_eq_mul₀ hd]
    linear_combination
      (env "c" * E * U * env "e" * env "b" * (p + 1)) * hkey +
      (env "c" * E * U * env "e" * env "b" * T) * hexp

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) :
    ReductionHolds I "x" rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.conditions rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals :=
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_mem_denominator_and_exponent_conditions I _
    (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Section01_01_03_04.conditionAETimesMPlusOneNonzero])
    (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero])

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder_holds_real_integer_exponents : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.Holds .real :=
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_mem_denominator_and_exponent_conditions FieldInterpretation.real _
    (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder]) (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder])

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder_holds_complex_integer_exponents : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.Holds .complex :=
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_mem_denominator_and_exponent_conditions FieldInterpretation.complex _
    (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder]) (by simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder])

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.Holds .real :=
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.Holds .complex :=
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.exPowerMTimesBinomialPower _root_.OSR.Toolkit.exPowerMTimesBinomialPowerPTimesBinomial _root_.OSR.Toolkit.integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne _root_.OSR.Rubi.rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.Section01_01_03_04.conditionAETimesMPlusOneNonzero _root_.OSR.Rubi.Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator _root_.OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem Section01_01_03_04.real_scaled_pow_add (e x m n : ℝ) (he : FieldInterpretation.real.lt 0 e)
    (hx : PowerExtension.real.powDefined x n) (hm : PowerExtension.real.powDefined (e * x) m) :
    PowerExtension.real.powDefined e n ∧ PowerExtension.real.pow e n ≠ 0 ∧
      PowerExtension.real.powDefined (e * x) (m + n) ∧ PowerExtension.real.pow (e * x) (m + n) =
        PowerExtension.real.pow (e * x) m * (PowerExtension.real.pow e n * PowerExtension.real.pow x n) :=
  Toolkit.real_scaled_pow_add_eq_mul e x m n (Or.inl he) hx hm

theorem Section01_01_03_04.complex_scaled_pow_add (e x m n : ℂ) (he : FieldInterpretation.complex.lt 0 e)
    (hx : PowerExtension.complex.powDefined x n) (hm : PowerExtension.complex.powDefined (e * x) m) :
    PowerExtension.complex.powDefined e n ∧ PowerExtension.complex.pow e n ≠ 0 ∧
      PowerExtension.complex.powDefined (e * x) (m + n) ∧ PowerExtension.complex.pow (e * x) (m + n) =
        PowerExtension.complex.pow (e * x) m * (PowerExtension.complex.pow e n * PowerExtension.complex.pow x n) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ e = r := by
    simp only [FieldInterpretation.complex] at he
    exact ⟨e.re, he.2.2, Complex.ext rfl he.2.1⟩
  have he0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rcases hx with hx | ⟨hx0, k, hk⟩
  · have hx0 := Complex.slitPlane_ne_zero hx
    have hs : (r : ℂ) * x ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hx ⊢
      simpa [hr, hr.ne'] using hx
    refine ⟨Or.inl (by simpa using hr), ?_, Or.inl hs, ?_⟩
    · exact fun h => he0 (Complex.cpow_eq_zero_iff _ _ |>.1 h).1
    · refine (Complex.cpow_add _ _ (mul_ne_zero he0 hx0)).trans (congrArg _ ?_)
      simp only [PowerExtension.complex]
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero he0 hx0), Complex.cpow_def_of_ne_zero he0,
        Complex.cpow_def_of_ne_zero hx0, Complex.log_ofReal_mul hr hx0, Complex.ofReal_log hr.le,
        ← Complex.exp_add]
      ring_nf
  · exact Toolkit.scaled_pow_add_eq_mul PowerDerivativeLaws.complex he0 hk (Or.inr ⟨hx0, k, hk⟩) hm

omit [CharZero 𝕜] in
/-- #16: raising the exponent of `e x`, when `m + n (p + 1) + 1 = 0`. -/
theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (scale : ∀ e x m n : 𝕜, I.lt 0 e → P.powDefined x n → P.powDefined (e * x) m →
      P.powDefined e n ∧ P.pow e n ≠ 0 ∧ P.powDefined (e * x) (m + n) ∧
        P.pow (e * x) (m + n) = P.pow (e * x) m * (P.pow e n * P.pow x n)) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.conditions
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.body
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.result rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, hor, -, -, -, -, ⟨ha, -⟩, hm⟩ := hcs
  obtain ⟨⟨hX, hN, hA⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have he0 := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hs (x : 𝕜) (h₁ : P.powDefined x n) (h₂ : P.powDefined (e * x) m) :=
    hor.elim (fun ⟨k, hk⟩ => Toolkit.scaled_pow_add_eq_mul K he0 ((I.toInt?_eq _ _).1 hk) h₁ h₂)
      fun h => scale e x m n h h₁ h₂
  have hXn := (hN.and hX).mono fun x hx => (hs x hx.1 hx.2).2.2.1
  obtain ⟨hen, hen0, -, hXn1⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).const_mul
      (c * (a * e * (m + 1))⁻¹)).add
    (h1.const_mul (d * (P.pow e n)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [hXn1, K.pow_add_one m hX0, K.pow_add_one p hA0]
  generalize P.pow (e * t) m = X
  generalize P.pow e n = en at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  linear_combination (-X * U * b * c * y) * hrel

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_03_04.real_scaled_pow_add

theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_03_04.complex_scaled_pow_add

/-- #16 without order conditions: at `a = 1`, `e = -1`, `n = 1/2`, `p = -3`, `b = c = d = m = 0`
and `x = 1` the integrand is defined, but the integral contains `(-x)^(1/2)`. -/
theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder_not_holds_real :
    ¬rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 1 else if s = "e" then -1 else if s = "n" then
    1/2 else if s = "p" then -3 else 0
  have hcs : ∀ c ∈ rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.real,
      FieldInterpretation.real]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.body := by
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds (by norm_num)
    exact ⟨h0.mono fun x h => Or.inr ⟨h.ne', 0, by simp⟩, h0.mono fun x h => Or.inl h⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
    Function.update] at hI
  exact hI.elim (by norm_num) (Toolkit.not_intCast_of_not_dvd 1 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder_not_holds_off_all_cuts :
    ¬rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.HoldsOffAllCuts .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "e" then -1 else if s = "n" then
    1/2 else if s = "p" then -3 else 0
  have hcs : ∀ c ∈ rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
      FieldInterpretation.complex]
    norm_num
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder.body := by
    simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
      FieldInterpretation.complex, Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    exact ⟨h0.mono fun x h => Or.inr ⟨Complex.slitPlane_ne_zero h, 0, by simp⟩, h0.mono fun x h =>
      Or.inl h⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_03_04Rule011XPowerTimesBinomialPowerTimesBinomialReductionAnyExponentOrder, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex,
    FieldInterpretation.complex, Function.update] at hI
  exact hI.elim (by norm_num [Complex.mem_slitPlane_iff]) (Toolkit.not_intCast_of_not_dvd 1 2 (by norm_num) (by norm_num))

end

end OSR.Rubi
