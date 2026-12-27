module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
public import OSR.Toolkit.LinearCombination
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

/-- integration.rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1))) (.var "d")) (.pow (.var "e") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "q"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 12131
  description := "RUBI 1.2.3.3 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:17" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#17"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Rubi.Section01_02_03_03.real_toInt_two _root_.OSR.Rubi.Section01_02_03_03.real_toInt_neg_one _root_.OSR.Rubi.Section01_02_03_03.real_toInt_neg_two

theorem rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.conditions rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.body rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.result rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))
    (rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1))) (.var "d")) (.pow (.var "e") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate, Defined, eval, hn] at h
  rcases hq : FieldInterpretation.real.toInt? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate, Defined, eval, hq] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have eqv := (FieldInterpretation.real.toInt?_eq _ _).mp hq
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hrel
  have hn2 : FieldInterpretation.real.toInt? (env "n2") = some (2*n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [hrel,en]; push_cast; ring)
  have hn1 : FieldInterpretation.real.toInt? (env "n" + -1) = some (n + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hq1 : FieldInterpretation.real.toInt? (env "q"+1) = some (q+1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eqv]; push_cast; ring)
  have hlt := hcs (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate])
  have hlt' : q < -1 := by
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, eqv] at hlt
    exact_mod_cast hlt
  have hcond := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hcond
  obtain ⟨⟨⟨hd,he⟩,hnz⟩,hqz⟩ := hcond
  have hdom := hF.self_of_nhds
  simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate, Defined, eval, hn,hq,hn2, show q < 0 by omega] at hdom
  have ht : n < 0 → t ≠ 0 := by tauto
  have hL : env "d" + env "e" * t ^ n ≠ 0 := by tauto
  have hOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (ht h); exact Or.inr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hd,he,hnz,hqz]
  · simp [IsDifferentiable, eval, Expr.varList, hn, hq1, hOk, hL,hd,he,hnz,hqz]
  · simp [Defined, eval, hn, hq1, hL,hd,he,hnz,hqz]
    exact ht
  · simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate, IsDifferentiable, eval, Expr.varList, hn, hq1, hOk, hL]
  · simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate, Defined, eval, hn, hq1,hL]
    exact ht
  · simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate, eval, derivativeExpr, hn,hn2,hq,hq1,hn1,Toolkit.real_zpow_two_mul,zpow_add_one₀ hL]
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
/-- #17: raising the exponent of `d + e x^n`. -/
theorem rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.conditions
      rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.body
      rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.result rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, -, -, ⟨⟨hd, he2⟩, hn0⟩, hq⟩ := hcs
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, -, hN2⟩ := hF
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
    (-((c * d ^ 2 + -(b * d * e) + a * e ^ 2) * (d * e ^ 2 * n * (q + 1))⁻¹))).add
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

theorem rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_real : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_off_all_cuts : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_complex : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction_holds_complex : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction, rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h2 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction_holds_real : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction, rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h2 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction_holds_real_integer_exponents : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction, rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h2 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting.conditions rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting.body rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting.result rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, H2, ⟨k1, rfl⟩, Hg1, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  exact ⟨⟨⟨H9, H10⟩, H9, H12⟩, rfl⟩

theorem rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting_holds_real : rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting_holds_complex : rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting.conditions rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting.body rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting.result rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  exact ⟨⟨⟨H7, H8⟩, H9⟩, rfl⟩

theorem rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting_holds_real : rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting_holds_complex : rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
