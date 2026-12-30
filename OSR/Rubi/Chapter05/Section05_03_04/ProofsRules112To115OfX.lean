module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules105To120WithPowersOfXAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.VaryingCuts
import OSR.IntegrationFindings
import OSR.Rubi.Chapter05.Section05_03_04.ProofsWithPrincipalValuesByRotation
import OSR.Rubi.Stated.Common
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.Syntax
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:104"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 15619
  description := "RUBI 5.3.4 #104"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:104" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#104"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate.body (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate, FieldInterpretation.real, Defined, eval, hq] at h
  have eq := (intValue?_eq_some_iff _ _).mp hq
  have idx0 : intValue? ((((q:ℝ) + 1) + -1) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((q:ℝ) + 1) : ℝ) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? ((q:ℝ) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10

  have guard0 := hcs (rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate.conditions[0]!) (by simp [rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate])
  norm_num [rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard0
  have guard1 := hcs (rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate.conditions[1]!) (by simp [rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate])
  norm_num [rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard1
  have intGuard0 : (q : ℤ) ≠ -1 := by exact_mod_cast guard0
  have h0 := hF.self_of_nhds
  norm_num [rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate, Defined, eval, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at h0
  have denomin : 1 + (env "c" * t)^2 ≠ 0 := by positivity
  have denomin' : 1 + (env "c")^2 * t^2 ≠ 0 := by positivity
  have denomInv : 1 + ((env "c" * t)⁻¹)^2 ≠ 0 := by positivity
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "d" + (env "e" * (t^2))) ≠ 0 ∨ 0 ≤ q := by nextDom
  have power0_1 : (env "d" + (env "e" * (t^2)))^(q + (1)) = (env "d" + (env "e" * (t^2)))^q * (env "d" + (env "e" * (t^2)))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" + (env "e" * (t^2)))^exponent)
      (show (q + (1)) = q+(1:ℕ) by omega)).trans (zpow_add_int (env "d" + (env "e" * (t^2))) q 1 dom0)
  try simp only [power0_1]
  generalize (env "d" + (env "e" * (t^2)))^q = W0
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #104: raising `q` by 1. -/
theorem rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate.conditions
      rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate.body rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate.result
      rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + c ^ 2 * x ^ 2 = 0 ∨ P.powDefined (1 + c ^ 2 * x ^ 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate_holds_real : rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule112XTimesQuadraticBinomialPowerTimesLinearInArccotReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 5.3.4 #105, with -e d^(-1) ≥ 0. -/
def rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:105"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "d") (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2))) (.var "x"))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.int 0)]
  priority := 206285
  description := "RUBI 5.3.4 #105"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:105" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#105"

theorem rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionNondegenerate.conditions rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionNondegenerate.body rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionNondegenerate.result rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, Hg2⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hn1 : a + I.arctan (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c * x)) (e := (k1 : 𝕜)) (r := (a + I.arctan (c
      * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, ])
  simp only [hp1.2]
  have hq_1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)]; field_simp
  have hn2 : x * I.root (-1 * e * d⁻¹) 2 - 1 ≠ 0 := fun h => H8 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) * (x * I.root (-1 * e
        * d⁻¹) 2 + 1) ^ 2) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn3 : (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + -1 * I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e
        * d⁻¹) 2 - 1) ^ 2 by ring]
    exact pow_ne_zero _ hn2
  have hn4 : x * I.root (-1 * e * d⁻¹) 2 + 1 ≠ 0 := fun h => H8 (by
    linear_combination (d ^ 2 * (x * I.root (-1 * e * d⁻¹) 2 - 1) ^ 2 * (x * I.root (-1 * e
        * d⁻¹) 2 + 1)) * h + -(x ^ 2 * (d * x ^ 2 * I.root (-1 * e * d⁻¹) 2 ^ 2 - 2 * d - e
        * x ^ 2)) * hq_1)
  have hn5 : (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 ≠ 0 := by
    rw [show (1 + I.root (-1 * e * d⁻¹) 2 * x) ^ 2 = (x * I.root (-1 * e * d⁻¹) 2 + 1) ^ 2 by ring]
    exact pow_ne_zero _ hn4
  have hn6 : 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 ≠ 0 := by
    rw [show 4 * d ^ 2 * I.root (-1 * e * d⁻¹) 2 = 4 * I.root (-1 * e * d⁻¹) 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3)))))) (pow_ne_zero _ H3)
  refine ⟨⟨⟨⟨H6, hp1.1⟩, ⟨H3, (L.rootDefined_of_nonneg _ Hg2)⟩, hn3⟩, ⟨H6, hp1.1⟩, ⟨H3,
      (L.rootDefined_of_nonneg _ Hg2)⟩, hn5⟩, ⟨⟨⟨H3, (L.rootDefined_of_nonneg _ Hg2)⟩, hn6⟩, ⟨H3,
      (L.rootDefined_of_nonneg _ Hg2)⟩, hn6⟩, ?_⟩
  have hx1 : (a + I.arctan (c * x) * b) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : I.root (-1 * e
      * d⁻¹) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H3))))
  have hn7 : 1 + -1 * I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn8 : 1 + I.root (-1 * e * d⁻¹) 2 * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn9 : d + e * x ^ 2 ≠ 0 := fun h => H8 (by linear_combination (d + e * x ^ 2) * h)
  have hn10 : d + e * x ^ 2 ≠ 0 := fun h => hn9 (by linear_combination h)
  have hs1 : d * I.root (-1 * e * d⁻¹) 2 ^ 2 = -e := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)]; field_simp
  generalize I.arctan (c * x) = X1 at *
  generalize (a + X1 * b) ^ k1 = X2 at *
  generalize I.root (-1 * e * d⁻¹) 2 = X3 at *
  obtain rfl : e = -(d * X3 ^ 2) := by linear_combination hs1
  generalize eD1 : 1 + -1 * X3 * x = D1 at *
  generalize eD2 : 1 + X3 * x = D2 at *
  generalize eD3 : d + (-(d * X3 ^ 2)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionNondegenerate_holds_real : rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionNondegenerate.HoldsForAllExponents .real := rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionNondegenerate_holds_complex : rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section PrintedSquaredQuadraticArctan

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed nonzero coefficients already guarantee a nonzero principal square root. -/
theorem rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion_holds_complex : rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion.HoldsForAllExponents .complex := by
  have H := rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionAnyCoefficients_holds_complex
  change rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionAnyCoefficients.HoldsOnDomain _ _ _ _ rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansionAnyCoefficients.body at H
  change rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion.HoldsOnDomain _ _ _ _ rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion.body
  intro env hc x hx
  apply H env ?_ x hx
  intro c h
  change c ∈ rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion.conditions ++ [_] at h
  obtain h | h := List.mem_append.mp h
  · exact hc c h
  obtain rfl := List.mem_singleton.mp h
  have hd := (hc (.ne (.var "d") (.int 0)) (by simp [rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion])).2.2
  have he := (hc (.ne (.var "e") (.int 0)) (by simp [rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion])).2.2
  norm_num [evalWithPowers] at hd he
  let q := -1 * env "e" * (env "d")⁻¹
  have hq : q ≠ 0 := by simp [q, hd, he]
  have hR := complex_root_sq .none q
  change FieldInterpretation.complex.root q 2 ^ 2 = q at hR
  have hh : FieldInterpretation.complex.root q 2 ≠ 0 := by
    intro hh
    apply hq
    simpa [hh] using hR.symm
  norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith, Expr.varList,
    evalWithPowers, FieldInterpretation.complex, PrincipalDomain.complex, intValue?_eq_some_iff,
    show ∃ k : ℤ, (2 : ℂ) = k from ⟨2, by norm_num⟩, hd, q, FieldInterpretation.withHeadInterpretation] at hh ⊢
  simpa only [PowerExtension.complex, Complex.cpow_neg_one] using hh

/-- With `d = e = 1`, the real source has a value but the written residual contains `√(-1)`. -/
theorem rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion_not_holds_real : ¬ rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion.HoldsForAllExponents .real := by
  let env : String → ℝ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion) rfl
    env (1 / 2 : ℝ) ?_ ?_ (rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion.integrals[0]) List.mem_cons_self ?_
  · intro c hc
    simp only [rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, evalWithPowers, evalArgumentsWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real, env, intValue?_eq_some_iff, show ∃ k : ℤ, (1 : ℝ) = k from ⟨1, by norm_num⟩]
  · have hnear : ∀ᶠ v in 𝓝 (1 / 2 : ℝ), (0 : ℝ) < v ∧ v < 1 := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hnear] with v hv
    have hx : 0 < v := by linarith [hv.1]
    have hq : 1 + v ^ 2 ≠ 0 := by positivity
    have hp : 0 < 1 + Real.arctan (v) := by
      have := Real.arctan_pos.2 (show 0 < (v : ℝ) by positivity)
      linarith
    norm_num [rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, evalWithPowers, evalArgumentsWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real, env, FieldInterpretation.fn, FieldInterpretation.fnDefined, hx.ne', hq, Real.rpow_neg_one, hp]
  · norm_num [rubi05_03_04Rule115XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredExpansion, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, evalWithPowers, evalArgumentsWithPowers, Function.update, FieldInterpretation.real, PowerExtension.real, env, intValue?_eq_some_iff]

end PrintedSquaredQuadraticArctan

end OSR.Rubi
