module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_06.StatedRules001To020
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02.Lemmas
import OSR.Toolkit.Algebraic
import OSR.Toolkit.BinomialConditions
import OSR.Toolkit.BinomialPowerRecurrences
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.QuadraticBinomialReductionCopies

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate : CalculusRule := {rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
  id := rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.id ++ "Nondegenerate"
  conditions := [.gt (.int (-1)) (.var "p")] ++ [.ne (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology

def Section01_01_02_06.sampleWithGivenACG (a c g : ℝ) (s : String) : ℝ :=
  if s="p" then -2 else if s="m" ∨ s="q" then 0 else
  if s="a" then a else if s="c" then c else if s="g" then g else 1

/-- `rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction` without the conditions `v ≠ 0` that its pattern implies. -/
def rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionWithoutImpliedConditions : CalculusRule := { rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with conditions := [.gt (.int (-1)) (.var "p")] }

theorem Section01_01_02_06.rule_before_correction_applies_with_nonzero_integrand (a c g : ℝ) (ha : a+1≠0) :
    (∀ guard ∈ rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionWithoutImpliedConditions.conditions, guard.Holds .real (sampleWithGivenACG a c g)) ∧
    (∀ᶠ z in 𝓝 (1:ℝ), Defined .real (Function.update (sampleWithGivenACG a c g) "x" z) rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionWithoutImpliedConditions.body) ∧
    eval .real (Function.update (sampleWithGivenACG a c g) "x" 1) rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionWithoutImpliedConditions.body ≠ 0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionWithoutImpliedConditions, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,sampleWithGivenACG]
  · have cont : ContinuousAt (fun z : ℝ => a+z^2) 1 := by fun_prop
    filter_upwards [cont.eventually_ne (by simpa using ha)] with v hv
    simpa [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionWithoutImpliedConditions, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,sampleWithGivenACG] using hv
  · norm_num [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionWithoutImpliedConditions, rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,eval,FieldInterpretation.real,sampleWithGivenACG,ha]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section01_01_02_06.real_intValue_add_one {v : ℝ} {j : ℤ} (hj : intValue? v=some j) :
    intValue? (v+1)=some (j+1) := (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hj];simp)

theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.body rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.result rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.integrals
  intro env gs t hF
  have gp := gs _ (show rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions[0]! ∈ rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions by simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction])
  have gd := gs _ (show rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions[1]! ∈ rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions by simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction])
  norm_num [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at gp gd
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hm] at h
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hp] at h
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hq] at h
  have em := (intValue?_eq_some_iff _ _).1 hm
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have eqv := (intValue?_eq_some_iff _ _).1 hq
  have hm1 := Section01_01_02_06.real_intValue_add_one hm
  have hp1 := Section01_01_02_06.real_intValue_add_one hp
  have hq1 := Section01_01_02_06.real_intValue_add_one hq
  have nzp : env "p" + 1 ≠ 0 := by linarith
  have det : env "b"*env "c" - env "a"*env "d" ≠ 0 := by
    simpa [sub_eq_add_neg] using gd.2
  have ha := gd.1.1
  have hg := gd.1.2
  have point (x : ℝ) (h : Defined FieldInterpretation.real (Function.update env "x" x) rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.body) :
      (m<0 → env "g"*x≠0) ∧ (p<0 → env "a"+env "b"*x^2≠0) ∧
      (q<0 → env "c"+env "d"*x^2≠0) := by
    simpa [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hm,hp,hq,and_assoc] using h
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction] at hj
    subst j
    filter_upwards [hF] with z hz
    obtain ⟨ml,pa,qc⟩ := point z hz
    norm_num [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hm,hp,hq,hp1]
    grind
  · filter_upwards [hF] with z hz
    obtain ⟨ml,pa,qc⟩ := point z hz
    norm_num [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm1,hp1,hq1,ha,hg,nzp,sub_eq_add_neg] at det ⊢
    grind
  · obtain ⟨ml,pa,qc⟩ := point t hF.self_of_nhds
    have hr := slopes _ (show rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.integrals[0]! ∈ rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.integrals by simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction])
    norm_num [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,eval,FieldInterpretation.real,hm,hp1,hq] at hr
    have hpp : (p:ℝ)+1≠0 := ep ▸ nzp
    have ans := Toolkit.hasDerivAt_quadratic_binomial_powers_recurrence
      (env "a") (env "b") (env "c") (env "d") (env "e") (env "f") (env "g") t
      m p q (Φ "I1") ha hg det hpp ml pa qc (by convert hr using 1; rw [←em,←ep,←eqv]; ring)
    norm_num [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,eval,assignmentWithIntegralValues,FieldInterpretation.real,hm,hp,hq,hm1,hp1,hq1]
    convert ans using 1
    funext x
    rw [←ep]
    simp only [mul_inv_rev, sub_eq_add_neg]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.6 #7: raising the exponent of `a + b x^2` next to `e + f x^2`. -/
theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions
      rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.body
      rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.result rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hp, ⟨ha, hg⟩, hs⟩ := hcs
  have h2 := (signs p).2 hp
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  have hCi := hC.mono fun x h => K.defined_add_one h
  have ht := right_ne_zero_of_mul hX0
  refine ⟨⟨⟨hX, hAi⟩, hC⟩, fun Φ h1 => ⟨⟨⟨⟨⟨hXi, hAi⟩, hCi⟩, Or.inl ⟨⟨⟨ha, hg⟩, hs⟩, h2⟩⟩,
    Or.inl ⟨⟨ha, hs⟩, h2⟩⟩, ?_⟩⟩
  refine (((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).const_mul _).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).mul (Toolkit.hasDerivAt_pow_even_quadratic K hCi.self_of_nhds)).mul_const
      _ |>.add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow (a + b * t ^ 2) p = U
  generalize P.pow (c + d * t ^ 2) q = V
  generalize hs' : b * c + -(a * d) = s at *
  generalize hz : a + b * t ^ 2 = z at hA0 ⊢
  generalize hw : c + d * t ^ 2 = w at hC0 ⊢
  field_simp
  subst hs' hz hw
  ring

theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_real : rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_02.real_exponent_ne_zero_of_order_condition

theorem rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_complex : rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_ne_of_pos_and_ne_of_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.conditions rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.body rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.result rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := g * x) (e := m + 2) (r := P.pow (g * x) m * (g * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * g * (m + 1) ≠ 0 := by
    rw [show a * g * (m + 1) = a * g * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : a * g ^ 2 * (m + 1) ≠ 0 := by
    rw [show a * g ^ 2 * (m + 1) = a * (m + 1) * g ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn1)) (pow_ne_zero _ H1)
  refine ⟨⟨⟨hp6.1, H10⟩, hp7.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H11⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
