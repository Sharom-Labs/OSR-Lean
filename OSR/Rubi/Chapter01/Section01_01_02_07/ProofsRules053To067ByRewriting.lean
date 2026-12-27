module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules038To067WithPowersOfLinear
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Algebraic
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SampleValues
import OSR.Toolkit.ScaledRootRatio
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_not_holds_of_laws_integer_exponents [CharZero K] (I : FieldInterpretation K) : ¬ ReductionHolds I "x" rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion.conditions rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion.body rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion.result rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion.integrals := by
  let sample := fun s:String => (1:K)
  apply not_reductionHolds_of_residual_integrand_undefined sample (1:K) ?_ ?_ ?_
  · norm_num [rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some]
  ·
    have h0 : ContinuousAt (fun z:K => 1+z) 1 := by fun_prop
    have v0 := h0.eventually_ne (by norm_num : (fun z:K => 1+z) 1 ≠ 0)
    filter_upwards [v0] with z v0
    norm_num [rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some] at *
    all_goals tauto
  · refine ⟨rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion.integrals[0], List.getElem_mem .., ?_⟩
    norm_num [rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion,Defined,eval,Condition.Holds,sample,Toolkit.toInt_neg_one,Toolkit.toInt_zero,Toolkit.toInt_one_eq_some,Toolkit.toInt_two,Toolkit.interpretation_toInt_three,Toolkit.toInt_four_eq_some]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_not_holds_real_integer_exponents : ¬ rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion.Holds .real := rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_not_holds_of_laws_integer_exponents _

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_not_holds_complex_integer_exponents : ¬ rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion.Holds .complex := rubi01_01_02_07Rule055QuadraticBinomialPowerOverLinearExpansion_not_holds_of_laws_integer_exponents _

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

/-- 1.1.2.7 #68 fails over `ℝ` at `a = -1`, `b = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting_not_holds_real : ¬rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting h (by simp [rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting, List.lookup])
    (fun s => if s = "a" then -1 else if s = "b" then 4 else 1)
    (by real_defined [rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting] at hΦ

/-- 1.1.2.7 #71 fails over `ℝ` at `a = -1`, `b = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting_not_holds_real : ¬rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting h (by simp [rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting, List.lookup])
    (fun s => if s = "a" then -1 else if s = "b" then 4 else 1)
    (by real_defined [rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting] at hΦ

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

/-- 1.1.2.7 #64 fails over `ℝ` at `n = -2`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting_not_holds_real : ¬rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := by
  intro h
  have hΦ := Toolkit.residual_integral_defined rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting h
    (fun s => if s = "n" then -2 else 1)
    (by real_defined [rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
  real_defined [rubi01_01_02_07Rule056LinearPowerTimesQuadraticBinomialPowerRewriting, substitutedValueAtWithPowers, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational]
    at hΦ

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_02_07Rule067LinearPowerTimesPowerOfQuadraticBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨ha, ⟨ha0, hb⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 : I.lt 0 (-1 * b * a⁻¹) := by
    rw [show -1 * b * a⁻¹ = -(b * a⁻¹) by ring]
    exact L.lt_neg _ hb
  have h4 := (L.root_of_pos _ h3).1
  have h5 := L.root_sq _ h4
  generalize I.root (-1 * b * a⁻¹) 2 = r at *
  have h6 : a + b * x ^ 2 = a * ((1 + r * x) * (1 + -1 * r * x)) := by
    have h7 : a * r ^ 2 = -b := by rw [h5]; field_simp
    linear_combination x ^ 2 * h7
  rw [h6] at h2 ⊢
  obtain ⟨h8, h9, h10⟩ := L.scale _ _ p (.inr ha) h2
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.conj (1 + r * x) (1 + -1 * r * x) 1 1 p (.inr ⟨h11, h11⟩) (by ring)
  obtain ⟨h13, h14⟩ := h12.1.1 h9
  exact ⟨⟨⟨h1, ⟨ha0, h4⟩, h13⟩, ⟨ha0, h4⟩, h14⟩, h8, by rw [h10, h12.2 h9]; ring⟩

theorem rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_07Rule064LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi

/-! ### Corrected rules that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The result has the factor a^(-1/3) for the list's a^(1/3). -/
def rubi01_01_02_07Rule053OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingCorrected : CalculusRule where
  id := "integration.rubi01_01_02_07Rule053OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingCorrected"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:123"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))
  result := (.app2 .mul (.pow (.var "a") (.app2 .mul (.int (-1)) (.pow (.int 3) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "e")) (.var "x")) (.pow (.var "d") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "e")) (.var "x")) (.pow (.var "d") (.int (-1))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))))]
  independent := ["d", "e", "a", "c"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int 9) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.var "a") (.int 0)]
  priority := 200686
  description := "RUBI 1.2.1.2 #123"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:123" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#123"

theorem Section01_01_02_07.one_third_ne_int [CharZero 𝕜] (n : ℤ) : (1 * 3⁻¹ : 𝕜) ≠ n := by
  intro h
  have h1 : (3 * n : 𝕜) = 1 := by rw [← h]; norm_num
  have h2 : (3 * n : ℤ) = 1 := by exact_mod_cast h1
  omega

theorem rubi01_01_02_07Rule053OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingCorrected_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (pos : ∀ u v p, I.lt 0 u → P.powDefined v p → P.powDefined (u * v) p)
    (inv : ∀ u, I.lt 0 u → I.lt 0 u⁻¹)
    (split : ∀ z p, P.powDefined ((1 - z) * (1 + z)) p → P.powDefined (1 - z) p ∧
      P.powDefined (1 + z) p ∧ P.pow ((1 - z) * (1 + z)) p = P.pow (1 - z) p * P.pow (1 + z) p) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule053OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingCorrected.conditions rubi01_01_02_07Rule053OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingCorrected.body
      rubi01_01_02_07Rule053OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingCorrected.result rubi01_01_02_07Rule053OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingCorrected.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule053OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨h9, hd, ha⟩ := hc
  obtain ⟨hT, hne⟩ := hF
  replace hT := hT.resolve_left fun ⟨n, h, _⟩ => Section01_01_02_07.one_third_ne_int n h
  obtain ⟨hD, -⟩ := mul_ne_zero_iff.1 hne
  have ha1 := L.powDefined_of_pos (p := 1 * 3⁻¹) ha
  have ha0 := L.pow.ne_zero _ _ ha1
  have hu : (1 - 3 * e * x * d⁻¹) * (1 + 3 * e * x * d⁻¹) = a⁻¹ * (a + c * x ^ 2) := by
    field_simp
    linear_combination -x ^ 2 * h9
  have hu1 : P.powDefined ((1 - 3 * e * x * d⁻¹) * (1 + 3 * e * x * d⁻¹)) (1 * 3⁻¹) := by
    rw [hu]
    exact pos _ _ _ (inv _ ha) hT
  have hT' : a + c * x ^ 2 = a * ((1 - 3 * e * x * d⁻¹) * (1 + 3 * e * x * d⁻¹)) := by
    rw [hu, mul_inv_cancel_left₀ ha0]
  obtain ⟨-, e1⟩ := L.alg.mul_base a _ (1 * 3⁻¹) (.inr ha) (hT' ▸ hT) hu1
  obtain ⟨d1, d2, e2⟩ := split _ _ hu1
  obtain ⟨d3, e3⟩ := L.shift (-1) 0 ha1 rfl (e := -1 * 3⁻¹) (by push_cast; ring) rfl
  have hs : (1 + -1 * 3 * e * x * d⁻¹ : 𝕜) = 1 - 3 * e * x * d⁻¹ := by ring
  rw [hs, hT', e1, e2, e3, zpow_zero, zpow_neg_one, mul_one]
  refine ⟨⟨⟨⟨hd, .inr d1⟩, hd, .inr d2⟩, mul_ne_zero (mul_ne_zero hD (L.pow_ne d1)) (L.pow_ne d2)⟩,
    .inr d3, ?_⟩
  simp only [mul_inv]
  ring

theorem rubi01_01_02_07Rule053OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingCorrected_holds_real : rubi01_01_02_07Rule053OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingCorrected.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule053OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingCorrected_holds_of_laws InterpretationLaws.real powDefined_pos_mul_real inv_pos_real powDefined_and_pow_one_sub_mul_one_add_real

theorem rubi01_01_02_07Rule053OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingCorrected_holds_complex : rubi01_01_02_07Rule053OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingCorrected.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule053OneOverProductOfLinearAndCubeRootOfQuadraticBinomialRewritingCorrected_holds_of_laws InterpretationLaws.complex powDefined_pos_mul_complex inv_pos_complex powDefined_and_pow_one_sub_mul_one_add_complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed square-root ratio, with the new radicand off its cut. -/
def rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting with
  id := "integration.rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))]
  description := "Square-root normalization away from the cut of the new radicand" }

def rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = 4`, `c = d = 1`, at `x = (1 + Complex.I) / 2`. -/
theorem rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_01_02_07Rule060SqrtLinearOverSqrtQuadraticBinomialRewriting, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ⊢
  casesm* _ ∧ _
  have hA : a ≠ 0 := by assumption
  have hB : b ≠ 0 := by assumption
  let W : ℂ → ℂ := fun x => a + b * x ^ 2
  let U : ℂ → ℂ := fun x => 1 + b * x ^ 2 * a⁻¹
  have fac : ∀ x, U x = a⁻¹ * W x := fun x => by dsimp [U, W]; field_simp [hA] <;> ring
  have hd : HasDerivAt W (b * (2 * t)) t := by
    simpa [W] using (((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a
  have slope : HasNonzeroDerivativeNear t U := by
    refine (((HasNonzeroDerivativeNear.sq t).const_mul (mul_ne_zero hB (inv_ne_zero hA))).const_add 1).congr ?_
    intro x
    dsimp [U] <;> ring
  refine ⟨⟨.of_forall (fun _ => by first | exact hA | exact ⟨hA, trivial⟩ | tauto), slope⟩, fun cut => ?_⟩
  have hW : I.rootDefined (W t) 2 := by assumption
  have hU : I.rootDefined (U t) 2 := rootDefined_complex_of_mem_slitPlane E cut
  have u0 : U t ≠ 0 := Complex.slitPlane_ne_zero cut
  have w0 : W t ≠ 0 := fun h => u0 (by rw [fac, h, mul_zero])
  have uR := (L.root_sq_eq_and_root_ne_zero ⟨hU, u0⟩).2.2.2
  have wR := (L.root_sq_eq_and_root_ne_zero ⟨hW, w0⟩).2.2.2
  refine ⟨?_, ?_, L.hasDerivAt_scaled_root_div_root_eq_zero (inv_ne_zero hA) hd hW w0 hU fac, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or, mul_inv, one_mul] at *
  all_goals try casesm* _ ∧ _
  all_goals try (solve | repeat' apply And.intro <;> first | assumption | trivial)
  generalize I.root (U t) 2 = R at uR ⊢
  generalize I.root (W t) 2 = S at wR ⊢
  field_simp

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed square-root ratio, with the new radicand off its cut. -/
def rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting with
  id := "integration.rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))]
  description := "Square-root normalization away from the cut of the new radicand" }

def rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = 4`, `c = d = 1`, at `x = (1 + Complex.I) / 2`. -/
theorem rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_01_02_07Rule063OneOverProductOfSqrtLinearAndSqrtQuadraticBinomialRewriting, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ⊢
  casesm* _ ∧ _
  have hA : a ≠ 0 := by assumption
  have hB : b ≠ 0 := by assumption
  let W : ℂ → ℂ := fun x => a + b * x ^ 2
  let U : ℂ → ℂ := fun x => 1 + b * x ^ 2 * a⁻¹
  have fac : ∀ x, U x = a⁻¹ * W x := fun x => by dsimp [U, W]; field_simp [hA] <;> ring
  have hd : HasDerivAt W (b * (2 * t)) t := by
    simpa [W] using (((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a
  have slope : HasNonzeroDerivativeNear t U := by
    refine (((HasNonzeroDerivativeNear.sq t).const_mul (mul_ne_zero hB (inv_ne_zero hA))).const_add 1).congr ?_
    intro x
    dsimp [U] <;> ring
  refine ⟨⟨.of_forall (fun _ => by first | exact hA | exact ⟨hA, trivial⟩ | tauto), slope⟩, fun cut => ?_⟩
  have hW : I.rootDefined (W t) 2 := by assumption
  have hU : I.rootDefined (U t) 2 := rootDefined_complex_of_mem_slitPlane E cut
  have u0 : U t ≠ 0 := Complex.slitPlane_ne_zero cut
  have w0 : W t ≠ 0 := fun h => u0 (by rw [fac, h, mul_zero])
  have uR := (L.root_sq_eq_and_root_ne_zero ⟨hU, u0⟩).2.2.2
  have wR := (L.root_sq_eq_and_root_ne_zero ⟨hW, w0⟩).2.2.2
  refine ⟨?_, ?_, L.hasDerivAt_scaled_root_div_root_eq_zero (inv_ne_zero hA) hd hW w0 hU fac, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or, mul_inv, one_mul] at *
  all_goals try casesm* _ ∧ _
  all_goals try (solve | repeat' apply And.intro <;> first | assumption | trivial)
  generalize I.root (U t) 2 = R at uR ⊢
  generalize I.root (W t) 2 = S at wR ⊢
  field_simp

end

end OSR.Rubi
