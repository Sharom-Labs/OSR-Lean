module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules051To066WithPowersOfCscAndLinearInCsc
public import OSR.Toolkit.MonomialPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem Section04_05_01_02.secant_sqrt_factors_defined_and_eq {a b d s : ℝ} (hs : s ≠ 0) (hd : d ≠ 0)
    (hp : 0 ≤ d*(1/s)) (hq : a+b*(1/s) ≠ 0) :
    0 ≤ d*s ∧ b+a*s ≠ 0 ∧
    Real.sqrt (d*s)*Real.sqrt (d*(1/s)) = |d| ∧
    |d| *d⁻¹*(Real.sqrt (d*s)*(b+a*s)⁻¹) = Real.sqrt (d*(1/s))*(a+b*(1/s))⁻¹ := by
  have hsquare : d*s = (d*(1/s))*s^2 := by field_simp
  have hpos : 0 ≤ d*s := hsquare ▸ mul_nonneg hp (sq_nonneg s)
  have hden : b+a*s = (a+b*(1/s))*s := by field_simp; ring
  have hn : b+a*s ≠ 0 := hden ▸ mul_ne_zero hq hs
  have hroot : Real.sqrt (d*s)*Real.sqrt (d*(1/s)) = |d| := by
    rw [← Real.sqrt_mul hpos, show d*s*(d*(1/s))=d^2 by field_simp, Real.sqrt_sq_eq_abs]
  refine ⟨hpos,hn,hroot,?_⟩
  rw [← hroot, hden]
  field_simp
  rw [Real.sq_sqrt hpos]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .root (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 13570
  description := "RUBI 4.5.1.2 #62"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:62" "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#62"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate.conditions
    rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate.body rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate.result rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate.integrals
  intro env hcs t hF
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hd := hcs (rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate.conditions[1]!) (by simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate])
  norm_num [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real] at hd
  let S (v : ℝ) := Real.sin (env "e"+env "f"*v)
  have hw : ∀ᶠ v in 𝓝 t, S v ≠ 0 ∧ 0 ≤ env "d"*(1/S v) ∧ env "a"+env "b"*(1/S v) ≠ 0 := by
    filter_upwards [hF] with v hv
    simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, RealFunctions.csc, S, i2, im, one_div] at hv ⊢
    tauto
  have facts := hw.mono fun v h => Section04_05_01_02.secant_sqrt_factors_defined_and_eq h.1 hd h.2.1 h.2.2
  constructor
  · intro i hi
    simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate] at hi
    subst i
    filter_upwards [facts] with v hv
    simpa [Defined, eval, FieldInterpretation.real, S, i2, im] using And.intro hv.1 hv.2.1
  · intro Φ hΦ
    constructor
    · filter_upwards [hw,facts] with v hw' hv
      simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, RealFunctions.csc, i2, im, one_div, S] at *
      tauto
    · have hI := hΦ ("I1",(rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate.integrals[0]!).2) (by simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate])
      simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate, eval, FieldInterpretation.real, im] at hI
      have he := hI.const_mul (|env "d"| *(env "d")⁻¹)
      apply (he.congr_deriv _).congr_of_eventuallyEq
      · filter_upwards [facts] with v hv
        simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, RealFunctions.csc, im, ← hv.2.2.1, S]
      · simpa [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate, eval, FieldInterpretation.real, RealFunctions.csc, S, i2, im] using facts.self_of_nhds.2.2.2

end

section
open OSR OSR.Calculus

/-- `rubi4512r61` with the conditions `a ≠ 0` and `f ≠ 0`. -/
def rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate : CalculusRule :=
  { rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction with
    id := rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "a") (.int 0), .ne
      (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.2 #61: raising `m` by 1. -/
theorem rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate.conditions
      rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate.body
        rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate.result
      rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate, rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hl1, hi1, hi2, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdfcot := hba.mono fun x h => fc.cot_of _ (fc.csc_ne _ h)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hbd.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real : rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_complex : rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting.conditions rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting.body rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting.result rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  replace H2 := H2.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H2 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (d * I.fn .csc (e + f * x)) 2 * (d * I.fn .csc (e + f * x))) 1 H2
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .csc (e + f * x) * h)
  have hc1 : PowerHasValue P (d ^ 2) 2⁻¹ _ := (PowerHasValue.of (Mo.sq 2⁻¹ (u := d) hn1)).congr
      (by first | ring1 | (field_simp <;> ring))
  have hm1 : PowerHasValue P (d * I.sin (e + f * x)) 2⁻¹ _ := (Mo.mul (Mo.inv (PowerHasValue.of
      (L.root_pow _ 2⁻¹ hr1 (L.pow.ne_zero _ _ H2)))) hc1).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1); simp only
        [L.fn.csc_eq]; first | ring1 | (field_simp <;> ring))
  have hr2 : I.rootDefined (d * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 hm1.1 (by norm_num)
  have hn4 : d * I.sin (e + f * x) ≠ 0 := by
    rw [show d * I.sin (e + f * x) = d * I.sin (e + f * x) by ring]
    exact mul_ne_zero (hn1) ((L.fn.csc_ne _ H1))
  have hn5 : I.root (d * I.sin (e + f * x)) 2 * (b + a * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (d * I.sin (e + f * x)) 2 * (b + a * I.sin (e + f * x)) = I.root (d * I.sin
        (e + f * x)) 2 * (a * I.sin (e + f * x) + b) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr2 hn4)) ((fun h => (L.fn.add_mul_sin_ne_zero_of_csc (a := a) (b := b)
        (u := e + f * x) (L.fn.csc_ne _ H1) H4) (by linear_combination h)))
  refine ⟨⟨hr2, hn5⟩, ⟨⟨hr2, H3, hr1⟩, fun _ => hn4, fun _ => FunctionHasDerivativeAt.csc L.fn H3 rfl, fun _ =>
      (L.pow.ne_zero _ _ H2)⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((-(d * f * ψ * I.root (d * I.fn .csc (e + f * x)) 2 * I.root (d * I.sin
      (e + f * x)) 2)) / 2) (L.fn.cot_csc (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(I.fn .csc (e + f * x) * d * I.root (d * I.fn .csc (e + f * x)) 2 *
      (a ^ 2 * I.cos (e + f * x) * f * I.sin (e + f * x) * ψ * I.root (d * I.sin
      (e + f * x)) 2 + a * b * I.cos (e + f * x) * I.fn .csc (e + f * x) * f * I.sin
      (e + f * x) * ψ * I.root (d * I.sin (e + f * x)) 2 + a * b * I.cos
      (e + f * x) * f * ψ * I.root (d * I.sin (e + f * x)) 2 + 2 * a * I.sin
      (e + f * x) + b ^ 2 * I.cos (e + f * x) * I.fn .csc (e + f * x) * f * ψ * I.root (d * I.sin
      (e + f * x)) 2))) / (2 * I.sin (e + f * x) * (a + b * I.fn .csc (e + f * x)) * (a * I.sin
      (e + f * x) + b))) (L.fn.sin_csc (e + f * x)) ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  have hx2 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hx3 : I.root (d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr2 hn4)
  have hn6 : b + a * I.sin (e + f * x) ≠ 0 := fun h => (fun h : (b) + (a) * I.sin
      (e + f * x) = 0 => (L.fn.add_mul_sin_ne_zero_of_csc (a := a) (b := b) (u := e + f * x)
      (L.fn.csc_ne _ H1) H4) (by linear_combination h)) (by linear_combination h)
  rw [show a * I.sin (e + f * x) + b = b + a * I.sin (e + f * x) by ring]
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (d * X1) 2 = X2 at *
  generalize I.sin (e + f * x) = X3 at *
  generalize I.root (d * X3) 2 = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize I.fn .cot (e + f * x) = X6 at *
  generalize eD1 : b + a * X3 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting_holds_real : rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting.HoldsForAllExponents .real := rubi04_05_01_02Rule064CscToThreeHalvesOverLinearInCscRewriting_holds_of_laws InterpretationLaws.real .real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReduction, rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate]) (by simp)
    rubi04_05_01_02Rule062PowerOfLinearInCscTimesCscPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting_holds_real_integer_exponents : rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate) rfl []
    (by simp [rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewriting, rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate]) (by simp)
    rubi04_05_01_02Rule063SqrtCscOverLinearInCscRewritingNondegenerate_holds_real_integer_exponents
