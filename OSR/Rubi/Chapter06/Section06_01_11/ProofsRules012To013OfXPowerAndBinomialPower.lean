module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_11.StatedRules001To022
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18322
  description := "RUBI 6.1.11 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh:13" "6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.11 (e x)^m (a+b x^n)^p sinh.m#13"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_real_integer_exponents : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.conditions rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.body rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.result rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.result) (rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have intN3 : FieldInterpretation.real.toInt? (-3:ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.real.toInt? (-2:ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0:ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3:ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4:ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : FieldInterpretation.real.toInt? ((env "p" + (1))) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u2 : FieldInterpretation.real.toInt? (((env "p" + (1)) + (-1))) = some p :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have g1 := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g1
  have hmn : m = n - 1 := by
    have hr : (m:ℝ) = n-1 := by rw [← em, ← en]; linarith [g1]
    exact_mod_cast hr
  have g2 := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g2
  have G2 : (p:ℤ) < (-1) := by
    change (env "p":ℝ) < (-1) at g2
    rw [ep] at g2
    exact_mod_cast g2
  have g4 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at g4
  have hd := hF.self_of_nhds
  trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3] at hd
  have src1 : p<0 → ((env "a" + (env "b" * ((t) ^ (n))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S5 : (p + 1)<0 → ((env "a" + (env "b" * ((t) ^ (n)))))≠0 := by
    intro h
    negativeDomain src1
  have od1S5 : ((env "a" + (env "b" * ((t) ^ (n)))))≠0 ∨ 0 ≤ (p + 1) := by by_cases h : (p + 1)<0; exact Or.inl (nd1S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S5 od1S5
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have src3 : m<0 → (env "e") ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd3S4 : m<0 → (env "e")≠0 := by
    intro h
    negativeDomain src3
  have od3S4 : (env "e")≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd3S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd3S4 od3S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef])
  · trigSimp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, sinhDef, coshDef, derivativeExpr]
    rw [mul_zpow (env "e") t m, hmn]
    have step : ((env "a" + (env "b" * ((t) ^ (n)))))^(p+1) = ((env "a" + (env "b" * ((t) ^ (n)))))^p*((env "a" + (env "b" * ((t) ^ (n))))) := zpow_succ_eq_zpow_mul_self _ _ (Or.inr (by omega))
    rw [step]
    generalize ((env "a" + (env "b" * ((t) ^ (n)))))^p = P
    generalize (env "e")^(n-1) = E
    generalize t^(n-1) = T
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.11 #13: raising `p` by 1. -/
theorem rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.conditions
      rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.body rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.result
      rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨hi1, he1, hl1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x m :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; linear_combination (1) * he1)
  have hmi : (∃ k : ℤ, m = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk + (1) * he1⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t m hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (c + d * x) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sinh _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t m = P.pow t n * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  have hsc2 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow e m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W4 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_real : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_off_all_cuts : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_complex : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.11 #12: rewriting as another integral. -/
theorem rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting.conditions
      rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting.body rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting.result
      rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.hsq (c + d * t)
  generalize I.fn UnaryOperation.sinh (c + d * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * t) = ch1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting_holds_real : rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting.HoldsForAllExponents .real :=
  rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting_holds_complex : rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_11Rule012XPowerTimesBinomialPowerTimesCoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy_holds_complex : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy, rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy_holds_real : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy, rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy_holds_real_integer_exponents : rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy, rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi06_01_11Rule013XPowerTimesBinomialPowerTimesSinhReductionListCopyNondegenerate_holds_real_integer_exponents
