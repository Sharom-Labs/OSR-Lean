module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedRules001To018
public import OSR.SymbolicDerivative.Laws
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.conditions rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.body
      rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.result rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -⟩ := hF
  refine ⟨⟨⟨hN, hA⟩, hN, hC⟩, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul e).add (h2.const_mul f) using 1
  ring

theorem rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_real : rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_complex : rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_01_03_05Rule011ThreeBinomialPowersExpansion with NeQ[b, 0] (numerically checked) -/
def rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r"))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "r", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .gt (.var "q") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 9047
  description := "rubi01_01_03_05Rule011ThreeBinomialPowersExpansion with NeQ[b, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:30" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#30"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.conditions rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.body
      rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.result rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨-, -, -, hb⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, ⟨hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩⟩,
    ⟨hN, hE⟩⟩, ⟨⟨⟨hN, hA⟩, ⟨hN, hC.mono fun v hv => K.defined_add_neg_one hv⟩⟩, ⟨hN, hE⟩⟩⟩,
    fun Φ h1 h2 => ⟨Or.inl hb, ?_⟩⟩
  have hi := K.mul_pow_neg_one hb
  convert (h1.const_mul (d * P.pow b (-1))).add (h2.const_mul ((b * c + -(a * d)) * P.pow b (-1))) using 1
  generalize P.pow b (-1) = Di at hi ⊢
  simp only [← sub_eq_add_neg]
  rw [K.pow_add_one p hAn, K.pow_eq_sub_one_mul q hCn]
  generalize P.pow (a + b * P.pow t n) p = W, P.pow (c + d * P.pow t n) (q - 1) = Y,
    P.pow (e + f * P.pow t n) r = Z
  linear_combination (-(W * Y * Z * (c + d * P.pow t n))) * hi

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_real : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_off_all_cuts : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_complex : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 800000 in
theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    (C : DerivativeLaws I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.conditions rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.body
    rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.result rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.integrals
  refine two_integral_expansion_holds_of_pointwise_eq C _ Toolkit.productOfThreeBinomialPowersPQMinusOneR (.app2 .mul Toolkit.xPowerN Toolkit.productOfThreeBinomialPowersPQMinusOneR) (.var "c") (.var "d")
    (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hq] at h0
  rcases hr : I.toInt? (env "r") with _ | r
  · simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hr] at h0
  have eq := (I.toInt?_eq _ _).mp hq
  have pos := hcs (.gt (.var "q") (.int 0)) (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator])
  have hpos : 0 < q := Toolkit.int_lt_of_interpretation_lt hlt (by simpa [Condition.Holds, Defined, eval, eq] using pos)
  have read : I.toInt? (env "q" + -1) = some (q + -1) := (I.toInt?_eq _ _).mpr (by simp [eq])
  norm_num [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn, hp, hq, hr] at h0
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, Toolkit.productOfThreeBinomialPowersPQMinusOneR, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, IsDifferentiable,
    eval, Expr.varList, hn, hp, hq, hr, read]
  all_goals try solve | grind -ring
  rw [← Toolkit.zpow_pred_mul_self (env "c" + env "d" * t^n) q hpos.ne' (by omega)]
  ring

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_real_integer_exponents : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.Holds .real :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_of_laws_integer_exponents DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_complex_integer_exponents : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.Holds .complex :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_of_laws_integer_exponents DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Linearity: `(…)(e + f x^n) = e (…) + f x^n (…)`. -/
theorem rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.conditions rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.body rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.result
      rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.integrals := by
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp only [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, Defined] at hw ⊢
      exact hw.1
    · filter_upwards [hF] with w hw
      simp only [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, Defined] at hw ⊢
      exact ⟨⟨hw.2.2.2, hw.1.1⟩, hw.1.2⟩
  · exact Eventually.of_forall fun _ => by simp [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, Defined]
  · simp only [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.integrals.map (·.1)) Φ "x" w)
        rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.result) = fun w => env "e" * Φ "I1" w + env "f" * Φ "I2" w := by
      funext w
      simp [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion, eval]
    ring

theorem rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_real_integer_exponents : rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.Holds .real := rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_complex_integer_exponents : rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion.Holds .complex :=
  rubi01_01_03_05Rule010TwoBinomialPowersTimesBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.5 #30** with `b ≠ 0`, `p < 0` and `q > 0`: `d (a + b xⁿ) + (b c - a d) = b (c + d xⁿ)`. -/
theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.conditions rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.body rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.result rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hb0 : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg_p := hc (.gt (.int 0) (.var "p")) (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate])
  have hg_q := hc (.gt (.var "q") (.int 0)) (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, Defined, eval, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  rcases hk_p : I.toInt? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, Defined, eval, hk_n, hk_p] at h
  have h_p : env "p" = (i : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  rcases hk_q : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_q : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  rcases hk_r : I.toInt? (env "r") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, Defined, eval, hk_n, hk_p, hk_q, hk_r] at h
  have h_r : env "r" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_r
  have hi0 : i < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_p
    rw [h_p] at hg_p
    have h' : I.lt ((i : ℚ) : 𝕜) ((((0 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_p
    exact_mod_cast (hlt _ _).1 h'
  have hk0 : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_q
    rw [h_q] at hg_q
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_q
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "p" + 1) = some (i + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : I.toInt? (env "q" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have e2' : I.toInt? (env "q" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (i < 0 → (env "a" + env "b" * w ^ j) ≠ 0) ∧ (k < 0 → (env "c" + env "d" * w ^ j) ≠ 0) ∧ (l < 0 → (env "e" + env "f" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, Defined, eval, hk_n, hk_p, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one] at h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_n, hk_p, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      obtain ⟨hj, hi, hk, hl⟩ := hw'
      exact ⟨⟨⟨hj, fun h => hi (by omega)⟩, hj, fun h => absurd h (by omega)⟩, hj, hl⟩
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_n, hk_p, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      obtain ⟨hj, hi, hk, hl⟩ := hw'
      exact ⟨⟨⟨hj, fun h => hi (by omega)⟩, hj, fun h => absurd h (by omega)⟩, hj, hl⟩
  · exact Eventually.of_forall fun w => by
      simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      exact hb0
  · simp only [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t ^ j) ^ (i + 1) * (env "c" + env "d" * t ^ j) ^ (k - 1) * (env "e" + env "f" * t ^ j) ^ l) t := by
      convert hΦ1 using 1
      simp [eval, hk_n, hk_p, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * t ^ j) ^ i * (env "c" + env "d" * t ^ j) ^ (k - 1) * (env "e" + env "f" * t ^ j) ^ l) t := by
      convert hΦ2 using 1
      simp [eval, hk_n, hk_p, hk_q, hk_r, e1, e2, e2', Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.body = (env "a" + env "b" * t ^ j) ^ i * (env "c" + env "d" * t ^ j) ^ k * (env "e" + env "f" * t ^ j) ^ l := by
      simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, eval, hk_n, hk_p, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.result) =
        fun w => env "d" * (env "b")⁻¹ * Φ "I1" w + (env "b" * env "c" + -1 * env "a" * env "d") * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hX : (env "a" + env "b" * t ^ j) ^ (i + 1) = (env "a" + env "b" * t ^ j) ^ i * (env "a" + env "b" * t ^ j) := Toolkit.zpow_add_one_of _ _ (Or.inl (ht.2.1 (by omega)))
    have hZ : (env "c" + env "d" * t ^ j) ^ k = (env "c" + env "d" * t ^ j) ^ (k - 1) * (env "c" + env "d" * t ^ j) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hX, hZ]
    have hb : env "b" * (env "b")⁻¹ = 1 := mul_inv_cancel₀ hb0
    generalize (env "a" + env "b" * t ^ j) ^ i = X
    generalize (env "c" + env "d" * t ^ j) ^ (k - 1) = Z
    generalize (env "e" + env "f" * t ^ j) ^ l = Y
    generalize (env "b")⁻¹ = bi at hb ⊢
    linear_combination (X * Z * Y * (env "c" + env "d" * t ^ j)) * hb

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.Holds .real :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate.Holds .complex :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #30: one factor `c + d x^n` is distributed. -/
theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.conditions
      rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.body
      rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.result rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.integrals := by
  intro env _ t hF
  simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul (c)).add (h2.const_mul (d)) using 1
  rw [K.pow_eq_pow_mul_zpow (-1) hC0 (show q + -1 = q + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * P.pow t n) q = U
  generalize P.pow t n = y at *
  simp only [zpow_neg, zpow_ofNat]
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_real : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_complex : rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule011ThreeBinomialPowersExpansionSplitNumerator_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_05Rule011ThreeBinomialPowersExpansion_holds_complex_integer_exponents : rubi01_01_03_05Rule011ThreeBinomialPowersExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansion, rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate]) (by simp)
    rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_05Rule011ThreeBinomialPowersExpansion_holds_complex : rubi01_01_03_05Rule011ThreeBinomialPowersExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansion, rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate]) (by simp)
    rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_05Rule011ThreeBinomialPowersExpansion_holds_real : rubi01_01_03_05Rule011ThreeBinomialPowersExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansion, rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate]) (by simp)
    rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_05Rule011ThreeBinomialPowersExpansion_holds_real_integer_exponents : rubi01_01_03_05Rule011ThreeBinomialPowersExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate) rfl []
    (by simp [rubi01_01_03_05Rule011ThreeBinomialPowersExpansion, rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate]) (by simp)
    rubi01_01_03_05Rule011ThreeBinomialPowersExpansionNondegenerate_holds_real_integer_exponents
