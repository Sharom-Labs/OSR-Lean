module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_02.StatedRules001To044
public import OSR.Toolkit.IntegerExponents
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_04_02Rule010CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule027PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule003LinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule002TwoPowersOfLinearInCscTimesQuadraticBinomialInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_02Rule020CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule028PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule004LinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule009CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule001TwoPowersOfLinearInCscTimesQuadraticInCscRewriting
  _root_.OSR.Rubi.rubi04_05_04_02Rule019CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule031PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule032PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule011CscTimesPowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule018PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule021CscSquaredTimesPowerOfLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule022CscSquaredTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule034PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule005CscPowerTimesLinearInCscTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule006CscPowerTimesLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule012CscTimesPowerOfLinearInCscTimesQuadraticBinomialInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule017PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule023PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule024PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule033PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule015PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule016PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_04_02Rule025PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscReduction
  _root_.OSR.Rubi.rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.4.2 #26: lowering `m` by 1. -/
theorem rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.conditions
      rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.body
      rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.result rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine ((((((hco.const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hb2.self_of_nhds
    (((hcs').const_mul _).const_add _))).mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds ((hcs').const_mul _))).mul_const
    _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz4
  clear hn2 hn3 hb20 hb40
  grind

theorem rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_real : rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_off_all_cuts : rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.HoldsOffAllCuts .complex :=
  rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_complex : rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

/-- integration.rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.var "n"))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.var "C") (.app2 .add (.var "m") (.var "n"))))) (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "d", "e", "f", "A", "C", "n", "m"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.var "m") (.int 0)]
  priority := 18620
  description := "RUBI 4.5.4.2 #26"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):26" "4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2).m#26"

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.5.4.2 #26 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.conditions rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.body rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.result rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.integrals) :
    ReductionHolds I "x" (rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.conditions ++ [.ne (.var "m") (.int 0)]) rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.body rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.result
      rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero_or_identity R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  have i0 : I.toInt? (0 : 𝕜) = some 0 := by simpa using I.toInt?_cast 0
  refine (fun q r => ⟨q.1, q.2.1, q.2.2, r⟩ : (_ ∧ _ ∧ _) → _ → _) ?_ ?_
  · integer_reading [rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction] at hc h0
    clear hF h i0
    generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = derivativeExpr,
      env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
    casesm* _ ∧ _
    casesm* Exists _, And _ _
    subst_vars
    try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
    integer_obligations []
  by_cases hab : env "a" = 0 ∧ env "b" = 0
  · -- the first base is 0 everywhere, and both sides are 0
    obtain ⟨ha, hb⟩ := hab
    integer_reading [rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction] at hc h0
    obtain ⟨k, hk, hk0⟩ : ∃ k : ℤ, env "m" = k ∧ 0 < k := by
      clear hF h
      casesm* _ ∧ _
      casesm* Exists _, And _ _
      refine ⟨_, by assumption, ?_⟩
      simp_all
      omega
    have h1 : (0 : 𝕜) ^ k = 0 := zero_zpow k hk0.ne'
    exact .inr (by simp [rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, eval, derivativeExpr, ha, hb, hk, I.toInt?_cast, h1])
  by_cases hd : env "d" = 0
  · obtain ⟨k, hk, hk0⟩ : ∃ k : ℤ, env "n" = k ∧ 0 ≤ k := by
      obtain ⟨⟨-, -, -, k, hk, h1⟩, -⟩ := h0
      exact ⟨k, by simpa [eval] using (I.toInt?_eq _ _).1 hk, by
        by_contra h2
        exact h1 (by omega) (by simp [eval, hd])⟩
    obtain rfl | hk0 := hk0.eq_or_lt
    · -- with `n = 0`, the value of `derivativeExpr` doesn't matter
      have hn : env "n" = 0 := by simpa using hk
      have closed : ∀ c ∈ rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.conditions, conditionHasClosedExponents c = true := by decide
      have hc' : ∀ c ∈ rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.conditions, c.Holds I (Function.update env "d" 1) := by
        have := fun c hm => hc c (List.mem_append_left _ hm)
        simpa [rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, Condition.Holds, Defined, eval] using this
      have hF' : ∀ᶠ v in 𝓝 t,
          Defined I (Function.update (Function.update env "d" 1) "x" v) rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction.body := by
        filter_upwards [hF] with v hv
        simpa [rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, Defined, eval, hd, hn, i0] using hv
      have key := (fun q : _ ∧ _ ∧ _ ∧ _ => h.integrand_eq_deriv_add_of_integer_exponents R rfl rfl rfl (by decide)
        (by decide) (by decide) (Function.update env "d" 1)
        (fun c hm => R.powers.conditionHoldsWithPowers _ c (closed c hm) (hc' c hm)) t hF' q.1 q.2.1 q.2.2.1
        q.2.2.2) (by
          integer_reading [rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction] at hc h0
          clear hF h hc' hF' closed i0 hd hk
          generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = derivativeExpr,
            env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
          casesm* _ ∧ _
          casesm* Exists _, And _ _
          subst_vars
          try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
          have z0 := T.eventually_add_mul_csc_ne_zero_of_or e hab (f := f) (by assumption) t
          have z1 := T.eventually_csc_linear_ne_zero e (f := f) (by assumption) t
          integer_obligations [z0, z1])
      right
      simpa [rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, eval, derivativeExpr, hd, hn, i0] using key
    · -- the second base is 0 everywhere, and both sides are 0
      have h1 : (0 : 𝕜) ^ k = 0 := zero_zpow k hk0.ne'
      exact .inr (by simp [rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, eval, derivativeExpr, hd, hk, I.toInt?_cast, h1])
  left
  integer_reading [rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction] at hc h0
  clear hF h i0
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "d" = derivativeExpr,
    env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  casesm* Exists _, And _ _
  subst_vars
  try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
  have z0 := T.eventually_add_mul_csc_ne_zero_of_or e hab (f := f) (by assumption) t
  have z1 := T.eventually_csc_linear_ne_zero e (f := f) (by assumption) t
  integer_obligations [z0, z1]

theorem rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.Holds .real :=
  rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_real

theorem rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex_integer_exponents : rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.Holds .complex :=
  rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_off_all_cuts

end

theorem rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_real : rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction) rfl [] (by simp [rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp) rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_real.off_all_cuts_real

theorem rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate_holds_complex : rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction) rfl [] (by simp [rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction, rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReductionNondegenerate]) (by simp) rubi04_05_04_02Rule026PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscReduction_holds_off_all_cuts

end

end OSR.Rubi
