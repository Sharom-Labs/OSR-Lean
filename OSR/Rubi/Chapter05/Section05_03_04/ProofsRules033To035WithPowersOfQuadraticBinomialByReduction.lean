module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules034To052WithPowersOfQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)]
  priority := 9627
  description := "RUBI 5.3.4 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:27" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#27"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, FieldInterpretation.real, Defined, eval, hq] at h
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

  have guard0 := hcs (rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.conditions[0]!) (by simp [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate])
  norm_num [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard0
  have guard1 := hcs (rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.conditions[1]!) (by simp [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate])
  norm_num [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard1
  have bound1 : q < -1 := by nextBound guard1
  have guard2 := hcs (rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.conditions[2]!) (by simp [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate])
  norm_num [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard2
  have guard3 := hcs (rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.conditions[3]!) (by simp [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate])
  norm_num [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at guard3
  have h0 := hF.self_of_nhds
  norm_num [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, Defined, eval, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10] at h0
  have denomin : 1 + (env "c" * t)^2 ≠ 0 := by positivity
  have denomin' : 1 + (env "c")^2 * t^2 ≠ 0 := by positivity
  have denomInv : 1 + ((env "c" * t)⁻¹)^2 ≠ 0 := by positivity
  have factorQ : (env "d" + env "e"*t^2) = env "d"*(1+(env "c"*t)^2) := by rw [guard0]; ring
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10]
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

/-- 5.3.4 #27: raising `q` by 1. -/
theorem rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.conditions
      rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.body rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.result
      rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬q + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W2 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate_holds_real : rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 5.3.4 #34: raising `q` by 1. -/
theorem rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction.conditions
      rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction.body rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction.result
      rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hg3 : ¬(q + 1) ^ 2 = 0 := by grind
  have hg4 : ¬q + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const
    _).fun_neg).fun_add (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W2 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

end

/-! Substitutions with a factor that is constant over ℝ -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction.conditions rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction.body rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction.result rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + c ^ 2 * d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (d + c ^ 2 * d
      * x ^ 2) 2 * (d + c ^ 2 * d * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)) (e := p + -1 * 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := p + -1 * 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p * ((a + b * I.arctan (c * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.arctan (c * x)) (e := p + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.arctan (c * x)) (e := p + -1 * 2) (r := P.pow (a + b
      * I.arctan (c * x)) p * ((a + b * I.arctan (c * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H8 ⊢
  have hn1 : c * d * I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := by
    rw [show c * d * I.root (d + c ^ 2 * d * x ^ 2) 2 = c * d * I.root (d + c ^ 2 * d
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H3)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))
  have hn2 : d * I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := by
    rw [show d * I.root (d + c ^ 2 * d * x ^ 2) 2 = d * I.root (d + c ^ 2 * d * x ^ 2) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))
  refine ⟨⟨⟨H5, hp5.1⟩, Or.inr hp1.1, H8⟩, ⟨⟨⟨⟨H5, hp2.1⟩, hr1, hn1⟩, ⟨H5, H6⟩, hr1, hn2⟩,
      ⟨fun _ => FunctionHasDerivativeAt.arctan ac H5 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H5 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩, ?_⟩
  have hx1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx2 : a + b * I.arctan (c * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H5)
  have hx4 : d + c ^ 2 * d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + (c * x) ^ 2 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction.heads rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction.heads], fun E _ =>
    rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction.heads rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
