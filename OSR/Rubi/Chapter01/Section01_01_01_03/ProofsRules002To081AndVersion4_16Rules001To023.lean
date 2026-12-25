module

public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To081AndUnreleasedRules070To072AndVersion4_16Rules001To069
public import OSR.SymDeriv
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules001To025
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (a + b x) (c + d x)^n (e + f x)^p, when d f (n + p + 2) ≠ 0 -/
def rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0)]
  priority := 9111
  description := "∫ (a + b x) (c + d x)^n (e + f x)^p, when d f (n + p + 2) ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:8" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#8"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.body
      rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨hd, hf⟩, hs⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  have hC0 := hC.self_of_nhds; have hE0 := hE.self_of_nhds
  have hCn := K.ne_zero _ _ hC0; have hEn := K.ne_zero _ _ hE0
  refine ⟨⟨hC, hE⟩, fun Φ hΦ => ⟨⟨⟨hC.mono fun v hv => K.defined_add_one hv,
      hE.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨hd, hf⟩, hs⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hd hf) hs)
  convert ((((K.hasDerivAt_affine_pow_sub_one (K.defined_add_one hC0)).const_mul b).mul
    (K.hasDerivAt_affine_pow_sub_one (K.defined_add_one hE0))).mul_const (P.pow (d * f * (n + p + 2)) (-1))).add
    (hΦ.const_mul ((a * d * f * (n + p + 2) + -(b * (d * e * (n + 1) + c * f * (p + 1)))) *
      P.pow (d * f * (n + p + 2)) (-1))) using 1
  generalize P.pow (d * f * (n + p + 2)) (-1) = Di at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right, ← sub_eq_add_neg]
  rw [K.pow_add_one n hCn, K.pow_add_one p hEn]
  generalize P.pow (c + d * t) n = Y, P.pow (e + f * t) p = Z
  linear_combination (-((a + b * t) * Y * Z)) * hi

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2))))))) (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0)]
  priority := 12104
  description := "RUBI 1.1.1.3 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:19" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#19"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.body
      rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨hd, hf⟩, hN⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  refine ⟨⟨hC, hE⟩, fun Φ h1 => ⟨⟨⟨hC.mono fun v hv => K.defined_add_one hv,
    hE.mono fun v hv => K.defined_add_one hv⟩, Or.inl ⟨⟨hd, hf⟩, hN⟩⟩, ?_⟩⟩
  have hC0 := hC.self_of_nhds; have hE0 := hE.self_of_nhds
  have hCn := K.ne_zero _ _ hC0; have hEn := K.ne_zero _ _ hE0
  have hi := K.mul_pow_neg_one (mul_ne_zero (mul_ne_zero hd hf) hN)
  have hL : HasDerivAt (fun v => b * (a + b * v)) (b * b) t := by
    simpa using (((hasDerivAt_id' t).const_mul b).const_add a).const_mul b
  convert ((((hL.mul (K.hasDerivAt_affine_pow_sub_one (K.defined_add_one hC0))).mul
    (K.hasDerivAt_affine_pow_sub_one (K.defined_add_one hE0))).mul_const (P.pow (d * f * (n + p + 3)) (-1))).add
    (h1.const_mul (P.pow (d * f * (n + p + 3)) (-1)))) using 1
  generalize P.pow (d * f * (n + p + 3)) (-1) = D at hi ⊢
  simp only [Pi.mul_apply, add_sub_cancel_right]
  rw [K.pow_add_one n hCn, K.pow_add_one p hEn]
  simp only [K.pow_two]
  generalize P.pow (c + d * t) n = X, P.pow (e + f * t) p = Y
  linear_combination (-(X * Y * (a + b * t) ^ 2)) * hi

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision.conditions rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision.body
    rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision.result rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision.integrals
  refine two_integral_expansion_holds_of_pointwise_eq C _ (Toolkit.productOfLinearPowersKAndP (.var "n")) (Toolkit.productOfLinearPowersKAndP (Toolkit.exponentPlusOne "n"))
    (Toolkit.linearRemainderAfterDivision "c" "d" "a" "b") (Toolkit.quotientOfVariables "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision])
  norm_num [Condition.Holds, Defined, eval] at hd
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision, Toolkit.linearExpression, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision, Toolkit.linearExpression, Defined, eval, hp] at h0
  norm_num [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision, Toolkit.linearExpression, Defined, eval, hn, hp] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision, Toolkit.productOfLinearPowersKAndP, Toolkit.linearExpression, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.exponentPlusOne,
    Defined, IsDifferentiable, eval, Expr.varList, hn, hp, Toolkit.toInt_add_one hn, Toolkit.toInt_neg_one, hd]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ n h0.1, Toolkit.linear_eq_remainder_add_ratio_mul_linear (env "c") _ (env "a") (env "b") t hd]
  ring

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision.Holds .real :=
  rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision.Holds .complex :=
  rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section06_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.conditions rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.body
    rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.result rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.integrals
  refine two_integral_expansion_holds_of_pointwise_eq C _ (Toolkit.linearABTimesLinearPowersKAndP (.var "n")) (Toolkit.linearABTimesLinearPowersKAndP (Toolkit.exponentPlusOne "n"))
    (Toolkit.linearRemainderAfterDivision "c" "d" "a" "b") (Toolkit.quotientOfVariables "d" "b") (by decide) (by decide) ?_
  intro env hcs t hF
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision])
  norm_num [Condition.Holds, Defined, eval] at hd
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision, Toolkit.linearExpression, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision, Toolkit.linearExpression, Defined, eval, hp] at h0
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  norm_num [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision, Toolkit.linearExpression, Defined, eval, hn, hp, two] at h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision, Toolkit.linearABTimesLinearPowersKAndP, Toolkit.linearExpression, Toolkit.linearRemainderAfterDivision, Toolkit.quotientOfVariables, Toolkit.exponentPlusOne,
    Defined, IsDifferentiable, eval, Expr.varList, hn, hp, Toolkit.toInt_add_one hn, Toolkit.toInt_neg_one, hd, two]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ n h0.1]
  linear_combination (env "a" + env "b"*t) * (env "c" + env "d"*t)^n *
    (env "e" + env "f"*t)^p * Toolkit.linear_eq_remainder_add_ratio_mul_linear (env "c") _ (env "a") (env "b") t hd

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.Holds .real :=
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.Holds .complex :=
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction with NeQ[Multiply[b, d, Add[p, Multiply[-1, 1]]], 0]; NeQ[Multiply[b, d], 0] (numerically checked) -/
def rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f")))) (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "p"]
  conditions := [.gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "d")) (.int 0)]
  priority := 9078
  description := "rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction with NeQ[Multiply[b, d, Add[p, Multiply[-1, 1]]], 0]; NeQ[Multiply[b, d], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:13" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#13"

/-- rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction with NeQ[Multiply[Add[p, 1], Add[Multiply[b, e], Multiply[-1, a, f]], Add[Multiply[d, e], Multiply[-1, c, f]]], 0]; NeQ[Multiply[Add[Multiply[b, e], Multiply[-1, a, f]], Add[Multiply[d, e], Multiply[-1, c, f]]], 0] (numerically checked) -/
def rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "f")) (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0),
    .ne (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0)]
  priority := 9091
  description := "rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction with NeQ[Multiply[Add[p, 1], Add[Multiply[b, e], Multiply[-1, a, f]], Add[Multiply[d, e], Multiply[-1, c, f]]], 0]; NeQ[Multiply[Add[Multiply[b, e], Multiply[-1, a, f]], Add[Multiply[d, e], Multiply[-1, c, f]]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:14" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#14"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- RUBI 1.1.1.3 #19 with the denominator required to be nonzero. -/
theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) :
    ReductionHolds I "x" rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.body
      rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.integrals := by
  intro env hc t hF
  have hd : env "d" * env "f" * (env "n" + env "p" + 3) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f"))
      (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))
      (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, Defined, eval, hkn, Toolkit.toInt_two] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, Defined, eval, hkp, Toolkit.toInt_two] at h
  have hn : env "n" = (n : K) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (p : K) := (I.toInt?_eq _ _).1 hkp
  have hkn1 : I.toInt? (env "n" + 1) = some (n + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (p + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.body →
      (n < 0 → env "c" + env "d" * w ≠ 0) ∧
      (p < 0 → env "e" + env "f" * w ≠ 0) := by
    intro w h
    simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, Defined, eval, hkn, hkp, Toolkit.toInt_two] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, hkn, hkp, Toolkit.toInt_two]
    exact h
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkn1, hkp1, Toolkit.toInt_neg_one, hd]
    exact ⟨fun h' => h.1 (by omega), fun h' => h.2 (by omega)⟩
  · simp only [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hE : ∀ w, eval I (assignmentWithIntegralValues env (rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.integrals.map (·.1)) Φ "x" w)
        rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.result =
      (env "b" * (env "a" + env "b" * w) * (env "c" + env "d" * w) ^ (n + 1) *
        (env "e" + env "f" * w) ^ (p + 1) + Φ "I1" w) *
        (env "d" * env "f" * (env "n" + env "p" + 3))⁻¹ := by
      intro w
      simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, eval, assignmentWithIntegralValues, hkn1, hkp1, Toolkit.toInt_neg_one]
      ring
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.body =
      (env "a" + env "b" * t) ^ 2 * (env "c" + env "d" * t) ^ n *
        (env "e" + env "f" * t) ^ p := by
      simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, eval, hkn, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.integrals.map (·.1)) Φ "x" w)
      rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.result) = fun w =>
      (env "b" * (env "a" + env "b" * w) * (env "c" + env "d" * w) ^ (n + 1) *
        (env "e" + env "f" * w) ^ (p + 1) + Φ "I1" w) *
        (env "d" * env "f" * (env "n" + env "p" + 3))⁻¹ from funext hE]
    have hu : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ n := by
      by_cases h : n < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hv : env "e" + env "f" * t ≠ 0 ∨ 0 ≤ p := by
      by_cases h : p < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hu1 : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ n + 1 := hu.imp_right (by omega)
    have hv1 : env "e" + env "f" * t ≠ 0 ∨ 0 ≤ p + 1 := hv.imp_right (by omega)
    have hI : HasDerivAt (Φ "I1")
      ((env "c" + env "d" * t) ^ n * (env "e" + env "f" * t) ^ p *
        (env "a" ^ 2 * env "d" * env "f" * (env "n" + env "p" + 3) -
          env "b" * (env "b" * env "c" * env "e" + env "a" *
            (env "d" * env "e" * (env "n" + 1) + env "c" * env "f" * (env "p" + 1))) +
          env "b" * (env "a" * env "d" * env "f" * (env "n" + env "p" + 4) -
            env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))) * t)) t := by
      simpa [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, eval, hkn, hkp, Toolkit.toInt_two, sub_eq_add_neg] using hΦ
    refine ((((((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).const_mul (env "b")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (n + 1) _ hu1)
        (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")))).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (p + 1) _ hv1)
        (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")))).add hI |>.mul_const _ |>.congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hu, Toolkit.zpow_add_one_of _ _ hv]
    rw [hn, hp] at hd ⊢
    push_cast at hd ⊢
    rw [mul_inv_eq_iff_eq_mul₀ hd]
    linear_combination (env "c" + env "d" * t) ^ n * (env "e" + env "f" * t) ^ p *
      three_linear_powers_reduction_identity (env "a") (env "b") (env "c") (env "d") (env "e") (env "f") (n : K) (p : K) t

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.Holds .real :=
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.Holds .complex :=
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.1.3 #2 when d f (n + p + 2) ≠ 0 -/
def rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0)]
  priority := 7130
  description := "RUBI 1.1.1.3 #2 when d f (n + p + 2) ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:2" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#2"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.3 #2** with `d f (n + p + 2) ≠ 0`. -/
theorem rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.conditions rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.body
      rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.result := by
  intro env hc t hF
  have hK : env "d" * env "f" * (env "n" + env "p" + 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "a" * env "d" * env "f" * (env "n" + env "p" + 2) +
      -1 * env "b" * (env "d" * env "e" * (env "n" + 1) + env "c" * env "f" * (env "p" + 1)) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkn1 : I.toInt? (env "n" + 1) = some (j + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.body →
      (j < 0 → env "c" + env "d" * w ≠ 0) ∧ (q < 0 → env "e" + env "f" * w ≠ 0) := by
    intro w h
    simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkn, hkp] at h
    tauto
  have hDG : ∀ w, (j < 0 → env "c" + env "d" * w ≠ 0) → (q < 0 → env "e" + env "f" * w ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.result := by
    intro w h1 h2
    simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkn1, hkp1, Toolkit.toInt_neg_one, hK]
    exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.result =
        env "b" * ((env "c" + env "d" * w) ^ (j + 1) * (env "e" + env "f" * w) ^ (q + 1)) *
          (env "d" * env "f" * (env "n" + env "p" + 2))⁻¹ := by
      intro w
      simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, eval, hkn1, hkp1, Toolkit.toInt_neg_one, mul_assoc]
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.body =
        (env "a" + env "b" * t) * (env "c" + env "d" * t) ^ j * (env "e" + env "f" * t) ^ q := by
      simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, eval, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.result) =
        fun w => env "b" * ((env "c" + env "d" * w) ^ (j + 1) * (env "e" + env "f" * w) ^ (q + 1)) *
          (env "d" * env "f" * (env "n" + env "p" + 2))⁻¹ from funext hE]
    have hC : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hC0 : env "c" + env "d" * t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hE1 : env "e" + env "f" * t ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hE0 : env "e" + env "f" * t ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hC)
      (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hE1)
        (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")))).const_mul
          (env "b")).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hC0, Toolkit.zpow_add_one_of _ _ hE0]
    generalize (env "c" + env "d" * t) ^ j = X
    generalize (env "e" + env "f" * t) ^ q = Y
    rw [hn, hp] at hK heq ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hK]
    linear_combination (-(X * Y)) * heq

theorem rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.Holds .real :=
  rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.Holds .complex :=
  rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.1.3 #9 when d^2 f^2 (n + p + 2) (n + p + 3) ≠ 0 -/
def rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "f", "n", "p"]
  conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0)]
  priority := 7240
  description := "RUBI 1.1.1.3 #9 when d^2 f^2 (n + p + 2) (n + p + 3) ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:9" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.3 #9** with `d² f² (n + p + 2) (n + p + 3) ≠ 0`. -/
theorem rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.conditions rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.body rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.result := by
  intro env hc t hF
  have hW : (env "d" ^ 2 * env "f" ^ 2 * (env "n" + env "p" + 2) * (env "n" + env "p" + 3)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have h1 : env "d" * env "f" * (env "n" + env "p" + 2) * (env "a" ^ 2 * env "d" * env "f" * (env "n" + env "p" + 3) + -1 * env "b" * (env "b" * env "c" * env "e" + env "a" * (env "d" * env "e" * (env "n" + 1) + env "c" * env "f" * (env "p" + 1)))) + -1 * env "b" * (env "d" * env "e" * (env "n" + 1) + env "c" * env "f" * (env "p" + 1)) * (env "a" * env "d" * env "f" * (env "n" + env "p" + 4) + -1 * env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkn1 : I.toInt? (env "n" + 1) = some (j + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.body →
      (j < 0 → (env "c" + env "d" * w) ≠ 0) ∧ (q < 0 → (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkn, hkp, Toolkit.toInt_two] at h
    tauto
  have hDG : ∀ w, (j < 0 → (env "c" + env "d" * w) ≠ 0) → (q < 0 → (env "e" + env "f" * w) ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.result := by
    intro w h1 h2
    have hW' := hW
    simp only [mul_ne_zero_iff] at hW'
    simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate, Defined, eval, hkn1, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩,
      ⟨⟨fun h0 => hW'.1.1.1 (by rw [h0]; ring), fun h0 => hW'.1.1.2 (by rw [h0]; ring)⟩,
        hW'.1.2⟩, hW'.2⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.result =
        env "b" * (env "c" + env "d" * w) ^ (j + 1) * (env "e" + env "f" * w) ^ (q + 1) * ((2 * env "a" * env "d" * env "f" * (env "n" + env "p" + 3) + -1 * env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))) + (env "b" * env "d" * env "f" * (env "n" + env "p" + 2)) * w) * (env "d" ^ 2 * env "f" ^ 2 * (env "n" + env "p" + 2) * (env "n" + env "p" + 3))⁻¹ := by
      intro w
      simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate, eval, hkn1, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.body =
        (env "a" + env "b" * t) ^ 2 * (env "c" + env "d" * t) ^ j * (env "e" + env "f" * t) ^ q := by
      simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate, eval, hkn, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.result) =
        fun w => env "b" * (env "c" + env "d" * w) ^ (j + 1) * (env "e" + env "f" * w) ^ (q + 1) * ((2 * env "a" * env "d" * env "f" * (env "n" + env "p" + 3) + -1 * env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))) + (env "b" * env "d" * env "f" * (env "n" + env "p" + 2)) * w) * (env "d" ^ 2 * env "f" ^ 2 * (env "n" + env "p" + 2) * (env "n" + env "p" + 3))⁻¹ from funext hE]
    have hC : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hC0 : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hE1 : (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hE0 : (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hC)
      (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))).const_mul (env "b")).mul
        (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hE1)
          (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")))).mul
        (((hasDerivAt_id' t).const_mul (env "b" * env "d" * env "f" * (env "n" + env "p" + 2))).const_add (2 * env "a" * env "d" * env "f" * (env "n" + env "p" + 3) + -1 * env "b" * (env "d" * env "e" * (env "n" + 2) + env "c" * env "f" * (env "p" + 2))))).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    rw [Toolkit.zpow_add_one_of _ _ hC0, Toolkit.zpow_add_one_of _ _ hE0]
    generalize (env "c" + env "d" * t) ^ j = X
    generalize (env "e" + env "f" * t) ^ q = Y
    simp only [hn, hp] at h1 hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    linear_combination (-(X * Y)) * h1

theorem rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.Holds .real :=
  rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.Holds .complex :=
  rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.3 #13** with `b d (p - 1) ≠ 0` and `p > 1`: `f² (a + b x) (c + d x) + R(x) = b d (e + f x)²`. -/
theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.body rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.result rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : (env "b" * env "d" * (env "p" + -1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : (env "b" * env "d") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate])
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk : 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [hp] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.body →
      (k < 0 → (env "e" + env "f" * w) ≠ 0) ∧ (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, Defined, eval, hkp, Toolkit.toInt_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  have e1 : I.toInt? (env "p" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e1' : I.toInt? (env "p" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e2 : I.toInt? (env "p" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e2' : I.toInt? (env "p" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    simp [Defined, eval, e2, e2', Toolkit.toInt_neg_one, Toolkit.toInt_two, h2', h3']
    first | done | omega | (intro h; omega) | tauto
  · exact Eventually.of_forall fun w => by
      have hW1' := hW1
      simp only [ne_eq, mul_eq_zero, not_or] at hW1'
      obtain ⟨⟨hb, hd⟩, hp1⟩ := hW1'
      simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, e1, e1', Toolkit.toInt_neg_one, hb, hd, hp1]
      first | done | exact fun h => absurd h (by omega) | (intro h; omega) | tauto
  · simp only [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "b" * env "d" * env "e" ^ 2 + -1 * env "a" * env "c" * env "f" ^ 2 + env "f" * (2 * env "b" * env "d" * env "e" + -1 * env "b" * env "c" * env "f" + -1 * env "a" * env "d" * env "f") * t) * (env "e" + env "f" * t) ^ (k - 2) * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, e2, e2', Toolkit.toInt_neg_one, Toolkit.toInt_two]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.body = (env "e" + env "f" * t) ^ k * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ := by
      simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, eval, hkp, Toolkit.toInt_neg_one]
    set u1 := (env "b" * env "d" * (env "p" + -1))⁻¹ with hu1_def
    set u2 := (env "b" * env "d")⁻¹ with hu2_def
    have hU1 : (env "b" * env "d" * (env "p" + -1)) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (env "b" * env "d") * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.result) =
        fun w => env "f" * (env "e" + env "f" * w) ^ (k - 1) * u1 + u2 * Φ "I1" w := by
      funext w
      simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, eval, assignmentWithIntegralValues, e1, e1', Toolkit.toInt_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp | tauto
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
      have := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ (Or.inr (by omega))) hlin).const_mul (env "f")).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    try simp only [Function.comp_def]
    rw [show k - 1 - 1 = k - 2 by ring]
    have hE2 : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 2) * (env "e" + env "f" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]
      congr 1; push_cast; ring
    rw [hE2]
    have hP : ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero ht.2.1 ht.2.2)
    generalize (env "e" + env "f" * t) ^ (k - 2) = Z
    generalize ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ = Pi at hP ⊢
    clear_value u1 u2
    simp only [hp] at hU1 ⊢
    push_cast
    linear_combination Z * ((-(env "f" ^ 2 * ((k : 𝕜) - 1) * u1)) * hP +
      (Pi * env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * u2) * hU1 +
      (Pi * (env "e" + env "f" * t) ^ 2 - Pi * env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * ((k : 𝕜) - 1) * u1) * hU2)

theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.Holds .real :=
  rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.Holds .complex :=
  rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

/-- **1.1.1.3 #14** with `(p + 1) (b e - a f) (d e - c f) ≠ 0` and `p < -1`: `f² (a + b x) (c + d x) + R(x) (e + f x) = (b e - a f) (d e - c f)`. -/
theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.body rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.result rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : ((env "p" + 1) * (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f")) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : ((env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f")) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate])
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [hp] at hg
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.body →
      (k < 0 → (env "e" + env "f" * w) ≠ 0) ∧ (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, Defined, eval, hkp, Toolkit.toInt_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  have e1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    simp [Defined, eval, e1, Toolkit.toInt_neg_one, h2', h3']
    first | done | exact fun h => h1' (by omega) | exact ⟨fun h => h1' (by omega), by simpa using hbe, by simpa using hde⟩ | tauto
  · filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    have hW1' := hW1
    simp only [ne_eq, mul_eq_zero, not_or] at hW1'
    obtain ⟨⟨hp1, hbe⟩, hde⟩ := hW1'
    simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, e1, Toolkit.toInt_neg_one, hp1, hbe, hde]
    first | done | exact fun h => h1' (by omega) | exact ⟨fun h => h1' (by omega), by simpa using hbe, by simpa using hde⟩ | tauto
  · simp only [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "b" * env "d" * env "e" + -1 * env "b" * env "c" * env "f" + -1 * env "a" * env "d" * env "f" + -1 * env "b" * env "d" * env "f" * t) * (env "e" + env "f" * t) ^ (k + 1) * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, e1, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.body = (env "e" + env "f" * t) ^ k * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ := by
      simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, eval, hkp, Toolkit.toInt_neg_one]
    set u1 := ((env "p" + 1) * (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f"))⁻¹ with hu1_def
    set u2 := ((env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f"))⁻¹ with hu2_def
    have hU1 : ((env "p" + 1) * (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f")) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : ((env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f")) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.result) =
        fun w => env "f" * (env "e" + env "f" * w) ^ (k + 1) * u1 + u2 * Φ "I1" w := by
      funext w
      simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, eval, assignmentWithIntegralValues, e1, Toolkit.toInt_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp | tauto
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
      have := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hE0 : (env "e" + env "f" * t) ≠ 0 := ht.1 (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hE0)) hlin).const_mul (env "f")).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ (Or.inl hE0)]
    have hP : ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero ht.2.1 ht.2.2)
    generalize (env "e" + env "f" * t) ^ k = Y
    generalize ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ = Pi at hP ⊢
    clear_value u1 u2
    simp only [hp] at hU1 ⊢
    push_cast
    linear_combination Y * ((-(env "f" ^ 2 * ((k : 𝕜) + 1) * u1)) * hP +
      (Pi * env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * u2) * hU1 +
      (Pi - Pi * env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * ((k : 𝕜) + 1) * u1) * hU2)

theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.Holds .real :=
  rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.Holds .complex :=
  rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.body rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.integrals := by
  intro env hc t hF
  have hN0 := hc (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN0
  have hN1 := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hN1
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, Defined, eval, hk_n, hk_p] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have e_n1 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have e_p1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1] at hw ⊢ <;>
    first | exact hw | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1, hN0, hN1] at hw ⊢ <;>
    first | done | exact hw | exact ⟨fun h => hw.1 (by omega), fun h => hw.2 (by omega)⟩ | exact fun h => hw (by omega) | tauto | (trace_state; sorry)
  · simp only [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1] at hw
    have hC0 : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · left; tauto
      · right; omega
    have hC1 : (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ j + 1 := by
      rcases hC0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hE0 : (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · left; tauto
      · right; omega
    have hE1 : (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hE0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hCd : HasDerivAt (fun w => env "c" + env "d" * w) (env "d" * 1) t := ((hasDerivAt_id' t).const_mul _).const_add _
    have hEd : HasDerivAt (fun w => env "e" + env "f" * w) (env "f" * 1) t := ((hasDerivAt_id' t).const_mul _).const_add _
    have hCp := HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hC1) hCd
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hE1) hEd
    try casesm* _ ∧ _
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.result) =
        fun w => ((((env "b" * (env "c" + (env "d" * w)) ^ (j + 1)) * (env "e" + (env "f" * w)) ^ (k + 1)) * ((env "d" * env "f") * ((env "n" + env "p") + 2))⁻¹) + ((((((env "a" * env "d") * env "f") * ((env "n" + env "p") + 2)) + (((-1) * env "b") * (((env "d" * env "e") * (env "n" + 1)) + ((env "c" * env "f") * (env "p" + 1))))) * ((env "d" * env "f") * ((env "n" + env "p") + 2))⁻¹) * Φ "I1" w)) := by
      funext w
      simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    refine ((((hCp.const_mul _).mul hEp).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    try rw [Toolkit.zpow_add_one_of _ _ hC0]
    try rw [Toolkit.zpow_add_one_of _ _ hE0]
    simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, hk_n, hk_p, e_n1, e_p1]
    simp only [h_n, h_p] at *
    push_cast
    first | (field_simp; ring) | (trace_state; sorry)

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.Holds .real := rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate.Holds .complex := rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.1.1.3 #12 fails over `ℝ` at `p = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion_not_holds_real : ¬rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion.HoldsForAllExponents .real := by
  show ¬rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion.HoldsForAllExponents .real
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion h (by simp [rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion, List.lookup])
    (fun s => if s = "p" then 1 / 2 else 1)
    (by real_defined [rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion] at hΦ

/-- 1.1.1.3 #22 fails over `ℝ` at `m = -2`, `n = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm_not_holds_real : ¬rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm.HoldsForAllExponents .real := by
  intro h
  have hΦ := RealCounterexample.closed_result_defined_at_one
    rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm h
    (fun s => if s = "m" ∨ s = "n" then -2 else 1)
    (by real_defined [rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.1.1.3 #15 fails over `ℝ` at `p = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion_not_holds_real : ¬rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion h (by simp [rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion, List.lookup])
    (fun s => if s = "p" then 1 / 2 else 1)
    (by real_defined [rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
  real_defined [rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.3 #3: rewriting as the same integral. -/
theorem rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.conditions
      rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.body rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.result
      rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_real : rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_complex : rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_01_03Version4_16Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #4: rewriting as the same integral. -/
theorem rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.conditions
      rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.body rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.result
      rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_real : rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_complex : rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_01_03Version4_16Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #11: rewriting as the same integral. -/
theorem rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated.conditions
      rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated.body rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated.result
      rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated_holds_real : rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated_holds_complex : rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #17: rewriting as the same integral. -/
theorem rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated.conditions
      rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated.body rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated.result
      rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated_holds_real : rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated_holds_complex : rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.1.1.3 #1: `(a + b x)^m (c + d x)^m = (a c + b d x²)^m` for an integer `m`, where
`b c + a d = 0`. -/
theorem rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting_holds_real : rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting.conditions
    rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting.body rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting.result
      rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting.integrals
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p,
    env "m" = m, env "e" = e, env "f" = f at *
  simp only [K.pow_two, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff] at *
  obtain ⟨hbc, hnm, ⟨k, hk⟩, -⟩ := hcs
  rw [FieldInterpretation.real.toInt?_eq] at hk
  subst hnm
  subst hk
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have e1 : ∀ x : ℝ, a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := fun x => by
    linear_combination (-x) * hbc
  have hP : ∀ᶠ x in 𝓝 t, a * c + b * d * x ^ 2 ≠ 0 := (hA.and hC).mono fun x h => by
    rw [e1]
    exact mul_ne_zero (Toolkit.base_ne_zero_of_pow_defined h.1) (Toolkit.base_ne_zero_of_pow_defined h.2)
  refine ⟨⟨hP.mono fun x h => Or.inr ⟨h, k, rfl⟩, hE⟩, fun Φ i1 => i1.congr_deriv ?_⟩
  rw [e1]
  simp only [Real.rpow_intCast]
  rw [mul_zpow]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.3 #6: raising `p` by 1. -/
theorem rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction.conditions
      rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction.body
        rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction.result
      rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn1, hk2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * t) (n + 1) = W1 at *
  generalize P.pow (e + f * t) (p + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e + f * t) p = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hw1 : c * f + -(d * e) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction_holds_real : rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction_holds_complex : rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction.HoldsForAllExponents
  .complex :=
  rubi01_01_01_03Version4_16Rule006LinearTimesTwoLinearPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1113r15` with the condition `b c - a d ≠ 0`. -/
def rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion with
    id := rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion.id ++ "Nondegenerate"
    conditions := [.nint (.var "p")] ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #15: splitting into two integrals. -/
theorem rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate.conditions
      rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate.body
        rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate.result
      rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate, rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize P.pow (e + f * t) p = W1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * t = z3 at *
  generalize hz4 : c + d * t = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz4
  grind

theorem rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.exponentMinusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerMPlusOneOfLinearAB
  _root_.OSR.Toolkit.productOfLinearPowersNAndP _root_.OSR.Toolkit.reciprocalOfBTimesMPlusOne _root_.OSR.Toolkit.threeLinearPowersByPartsBoundaryTerm _root_.OSR.Toolkit.derivativeOfLinearPower
  _root_.OSR.Toolkit.threeLinearPowersByPartsRemainingIntegrand _root_.OSR.Toolkit.negativeReciprocalOfBTimesMPlusOne _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm _root_.OSR.Toolkit.productOfLinearPowersMNMinusOneP
  _root_.OSR.Toolkit.cTimesFirstPlusDTimesSecondIntegral _root_.OSR.Toolkit.integrandsOfLinearFactorSplit _root_.OSR.Toolkit.productOfThreeLinearPowers _root_.OSR.Toolkit.integrandsWithMiddleLinearPowerLowered
  _root_.OSR.Rubi.Section01_01_01_03.integrandsLoweringFirstExponent _root_.OSR.Toolkit.linearABTimesLinearPowersKAndP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #2: a linear factor times two powers, when the remaining integral vanishes. -/
theorem rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.conditions
      rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.body
      rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hrel, ⟨hd, hf⟩, hs⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hEi := hE.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hEi
  refine ⟨by tauto, ?_⟩
  have h := ((K.hasDerivAt_affine_pow_div hCi.self_of_nhds).mul
    (K.hasDerivAt_affine_pow_div hEi.self_of_nhds)).const_mul (b * (d * f * (n + p + 2))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (1) hC0 (show n + 1 = n + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow (1) hE0
    (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = U, P.pow (e + f * t) p = V
  simp only [zpow_ofNat]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzC, ← hzE]
  linear_combination (U * V) * hrel

theorem rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #9: the square of a linear factor times two powers, when the remaining integral vanishes. -/
theorem rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.conditions
      rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.body
      rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, hrel, ⟨⟨hd2, hf2⟩, hs⟩, hr⟩ := hcs
  have hd : d ≠ 0 := fun h => hd2 (by simp [h])
  have hf : f ≠ 0 := fun h => hf2 (by simp [h])
  obtain ⟨hC, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hEi := hE.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hEi
  refine ⟨by tauto, ?_⟩
  have hL := ((hasDerivAt_id' t).const_mul (b * d * f * (n + p + 2))).const_add
    (2 * a * d * f * (n + p + 3) - b * (d * e * (n + 2) + c * f * (p + 2)))
  have h := (((K.hasDerivAt_affine_pow_div hCi.self_of_nhds).mul
    (K.hasDerivAt_affine_pow_div hEi.self_of_nhds)).mul hL).const_mul
    (b * (d ^ 2 * f ^ 2 * (n + p + 2) * (n + p + 3))⁻¹)
  convert h using 1
  · funext v; simp only [Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq_pow_mul_zpow (1) hC0 (show n + 1 = n + ((1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow (1) hE0
    (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t) n = U, P.pow (e + f * t) p = V
  simp only [zpow_ofNat]
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzC, ← hzE]
  linear_combination (U * V) * hrel

theorem rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #13: one division step, lowering the exponent of `e + f x`. -/
theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.conditions
      rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.body
      rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.result rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨⟨hb, hd⟩, hp⟩, -⟩ := hcs
  obtain ⟨hE, hD⟩ := hF
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hAC : a + b * t ≠ 0 ∧ c + d * t ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hAC
  have hEi := hE.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hEi
  have hEj := hE.mono fun x hx => K.defined_add_int (-2) hx
  push_cast at hEj
  refine ⟨by tauto, fun Φ h1 => ⟨by simp_all, ?_⟩⟩
  have h := ((K.hasDerivAt_affine_pow_div hEi.self_of_nhds).const_mul (f * (b * d * (p + -1))⁻¹)).add
    (h1.const_mul ((b * d)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-1) hE0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow (-2) hE0
    (show p + -2 = p + ((-2 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (e + f * t) p = U
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzA, ← hzC, ← hzE]
  ring

theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #14: one division step, raising the exponent of `e + f x`. -/
theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.conditions
      rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.body
      rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.result rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨⟨hp, hr⟩, hs⟩, -⟩ := hcs
  obtain ⟨hE, hD⟩ := hF
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hAC : a + b * t ≠ 0 ∧ c + d * t ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hAC
  have hEi := hE.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hEi
  refine ⟨by tauto, fun Φ h1 => ⟨by simp_all, ?_⟩⟩
  have h := ((K.hasDerivAt_affine_pow_div hEi.self_of_nhds).const_mul
    (f * ((p + 1) * (b * e + -(a * f)) * (d * e + -(c * f)))⁻¹)).add
    (h1.const_mul (((b * e + -(a * f)) * (d * e + -(c * f)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (1) hE0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (e + f * t) p = U
  simp only [zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  generalize hr' : b * e + -(a * f) = r at hr ⊢
  generalize hs' : d * e + -(c * f) = s at hs ⊢
  field_simp
  rw [← hzA, ← hzC, ← hzE, ← hr', ← hs']
  ring

theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #19: one factor `a + b x = (a - c b / d) + (b / d) (c + d x)` is transferred. -/
theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.conditions
      rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.body
      rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.result rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hd⟩ := hcs
  obtain ⟨hC, hE⟩ := hF
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (a - c * (b * d⁻¹))).add (h2.const_mul (b * d⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (1) hC0 (show n + 1 = n + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  simp only [zpow_one]
  field_simp
  ring

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_real : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_complex : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision.HoldsForAllExponents .complex :=
  rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionWithoutDivision_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_01_03Rule081ThreeLinearPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_01_03Rule081ThreeLinearPowersSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_01_01_03Rule081ThreeLinearPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_01_03Rule081ThreeLinearPowersSubstitution .complex :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction with
  id := rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "c") (.var "f"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)]}

theorem rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold,
    ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
      env "f" = f, env "p" = p at *
  obtain ⟨-, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 1 0 0
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' => Ho1'
      (by linear_combination 1 * h0))
  have hn2 : c * f - d * e ≠ 0 := fun h => H6 (by linear_combination h)
  have hn3 : d ^ 2 * (d * e + -1 * c * f) * (n + 1) ≠ 0 := by
    rw [show d ^ 2 * (d * e + -1 * c * f) * (n + 1) = (-1) * (n + 1) * d ^ 2 * (c * f - d
        * e) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ H2)) (hn2)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : d * e + -1 * c * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize eD1 : d * e + -1 * c * f = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction with
  id := rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "f"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)]}

theorem rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold,
    ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, Hg1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = -n - p - 2 := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - p - 2) + 1) (r := P.pow (a + b
      * x) (-n - p - 2) * (a + b * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := (-n - p - 2) + 1 + -1) (r := P.pow (a + b
      * x) (-n - p - 2)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * f - b * e ≠ 0 := fun h => H7 (by linear_combination h)
  have hn2 : n + p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn3 : ((-n - p - 2) + 1) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show ((-n - p - 2) + 1) * (b * e + -1 * a * f) = (a * f - b * e) * (n + p + 1) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨⟨hp1.1, hp6.1⟩, H10⟩, ⟨⟨⟨⟨hp1.1, H9⟩, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : (-n - p - 2) + 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : b * e + -1 * a * f ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p - 2) = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : (-n - p - 2) + 1 = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_01_01_03Version4_16Rule021ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction with
  id := rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.var "e"))) (.int 0), .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)]}

theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold,
    ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = -n - p - 3 := by linear_combination hq1
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - p - 3) + 1) (r := P.pow (a + b
      * x) (-n - p - 3) * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x) (e := (-n - p - 3) + 1 + -1) (r := P.pow (a + b
      * x) (-n - p - 3)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H7 (by linear_combination h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : ((-n - p - 3) + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show ((-n - p - 3) + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) = (-1) * (a * d - b
        * c) * (a * f - b * e) * (n + p + 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (H9)
  refine ⟨⟨⟨hp1.1, H11⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : (-n - p - 3) + 1 ≠ 0 := fun h => H9 (by linear_combination -h)
  have hn5 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p - 3) = X3 at *
  generalize eD1 : (-n - p - 3) + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_01_01_03Version4_16Rule023ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction_holds_complex : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression, rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction]) (by simp)
    rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction_holds_real : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression, rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction]) (by simp)
    rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReduction, Section01_01_01_03.nPlusPPlusTwo, Toolkit.sumExpression, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm_holds_complex_integer_exponents : rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm_holds_complex : rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm_holds_real : rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm_holds_real_integer_exponents : rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule010LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction_holds_complex_integer_exponents : rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction_holds_real_integer_exponents : rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm_holds_complex_integer_exponents : rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm_holds_real_integer_exponents : rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction_holds_complex_integer_exponents : rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction_holds_real_integer_exponents : rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction_holds_complex_integer_exponents : rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction_holds_real_integer_exponents : rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule008LinearTimesTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction_holds_complex : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction]) (by simp)
    rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction_holds_real : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction]) (by simp)
    rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction_holds_complex : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction]) (by simp)
    rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction_holds_real : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction]) (by simp)
    rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm_holds_complex : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm]) (by simp)
    rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm_holds_real : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm]) (by simp)
    rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm_holds_complex : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm_holds_real : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm, rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h2 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "e")) (.app2 .mul (.var "a") (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 4))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 2)))))))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h5 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule009LinearSquaredTimesTwoLinearPowersClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm_holds_real : rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate]) (by simp)
    rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm_holds_complex : rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm, rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate]) (by simp)
    rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction_holds_real : rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction_holds_complex : rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction, rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction_holds_real : rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate]) (by simp)
    rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction_holds_complex : rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate]) (by simp)
    rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction_holds_real : rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction_holds_complex : rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction, rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_complex
