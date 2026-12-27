module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_02_03_03.Lemmas.RealIntegerLiterals
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1))) (.var "d")) (.pow (.var "e") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "c", "d", "e", "n", "n2", "q"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 12146
  description := "RUBI 1.2.3.3 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:18" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#18"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Rubi.Section01_02_03_03.real_toInt_two _root_.OSR.Rubi.Section01_02_03_03.real_toInt_neg_one _root_.OSR.Rubi.Section01_02_03_03.real_toInt_neg_two

theorem rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.conditions rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.body rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.result rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))
    (rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1))) (.var "d")) (.pow (.var "e") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hn] at h
  rcases hq : FieldInterpretation.real.toInt? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hq] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have eqv := (FieldInterpretation.real.toInt?_eq _ _).mp hq
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hrel
  have hn2 : FieldInterpretation.real.toInt? (env "n2") = some (2*n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [hrel,en]; push_cast; ring)
  have hn1 : FieldInterpretation.real.toInt? (env "n" + -1) = some (n + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hq1 : FieldInterpretation.real.toInt? (env "q"+1) = some (q+1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eqv]; push_cast; ring)
  have hlt := hcs (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate])
  have hlt' : q < -1 := by
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, eqv] at hlt
    exact_mod_cast hlt
  have hcond := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hcond
  obtain ⟨⟨⟨hd,he⟩,hnz⟩,hqz⟩ := hcond
  have hdom := hF.self_of_nhds
  simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hn,hq,hn2, show q < 0 by omega] at hdom
  have ht : n < 0 → t ≠ 0 := by tauto
  have hL : env "d" + env "e" * t ^ n ≠ 0 := by tauto
  have hOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (ht h); exact Or.inr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hd,he,hnz,hqz]
  · simp [IsDifferentiable, eval, Expr.varList, hn, hq1, hOk, hL,hd,he,hnz,hqz]
  · simp [Defined, eval, hn, hq1, hL,hd,he,hnz,hqz]
    exact ht
  · simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate, IsDifferentiable, eval, Expr.varList, hn, hq1, hOk, hL]
  · simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hn, hq1,hL]
    exact ht
  · simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate, eval, derivativeExpr, hn,hn2,hq,hq1,hn1,Toolkit.real_zpow_two_mul,zpow_add_one₀ hL]
    have hn' : n ≠ 0 := by intro hz; apply hnz; simp [en,hz]
    have ht' := Toolkit.real_zpow_add_neg_one_mul t n hn' ht
    field_simp [hd,he,hnz,hqz]
    rw [← ht']
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #18: raising the exponent of `d + e x^n`, `b = 0`. -/
theorem rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.conditions
      rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.body
      rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.result rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "n" = n, env
    "n2" = n2 at *
  obtain ⟨rfl, -, -, ⟨⟨hd, he2⟩, hn0⟩, hq⟩ := hcs
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_pow_div hn1
  have he : e ≠ 0 := fun h => he2 (by simp [h])
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_id' t).mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v n)
    hDi.self_of_nhds
    ((hy.const_mul e).const_add d))).const_mul
    (-((c * d ^ 2 + a * e ^ 2) * (d * e ^ 2 * n * (q + 1))⁻¹))).add
      (hΦ.const_mul ((n * (q + 1) * d * e ^ 2)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [(double_and_negative_power_values K combine hn1).2.2.1, K.pow_add_one q hD0]
  generalize P.pow (d + e * P.pow t n) q = W
  generalize P.pow t n = y at *
  generalize hz : d + e * y = z at hD0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_real : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_off_all_cuts : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_complex : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction_holds_complex : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction, rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h2 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction_holds_real : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction, rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h2 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction_holds_real_integer_exponents : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction, rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h2 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_real_integer_exponents
