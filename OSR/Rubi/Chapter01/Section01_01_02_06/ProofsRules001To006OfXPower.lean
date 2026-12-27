module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_06.StatedRules001To020
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.QuadraticBinomialReductionCopies

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.conditions rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.body rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.result rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_pred_isInteger I env (guards (.int Toolkit.halfOfMMinusOne) (by simp [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Toolkit.halfOfMMinusOne]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h
    rcases hr : I.toInt? (env "r") with _|jr
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "c"+(env "d"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "c"+(env "d"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h ⊢
      tauto
    have near2 : ∀ᶠ u in 𝓝 (t^2), jr<0 → (env "e"+(env "f"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "e"+(env "f"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1,near2] with u wdom d0 d1 d2
      simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq,hr]
      rw [← Toolkit.sq_zpow_mul_self j t avoid]
      ring

theorem rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.Holds .real := rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_complex_integer_exponents : rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.Holds .complex := rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.6 #3: rewriting as the same integral. -/
theorem rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated.conditions
      rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated.body rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated.result
      rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_real : rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule003XPowerTimesThreeQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_06Rule007XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction _root_.OSR.Rubi.rubi01_01_02_06Rule013XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion _root_.OSR.Rubi.rubi01_01_02_06Rule014XPowerTimesThreeQuadraticBinomialPowersExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.6 #1: the substitution `u = x^2` when `(m - 1) / 2` is an integer. -/
theorem rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.conditions rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.body
      rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.result rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨⟨hX, hA⟩, hC⟩, hE⟩ := hF
  have ht := K.ne_zero _ _ hX.self_of_nhds
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    rw [← hk]
    field_simp
    ring
  have he : t ^ (2 * k + 1) = (t ^ 2) ^ k * t := by
    rw [zpow_add₀ ht, zpow_mul, zpow_one]
    norm_cast
  rw [hk]
  refine ⟨⟨⟨⟨K.defined_intCast_nhds_of_ne_zero (pow_ne_zero 2 ht) k, K.defined_affine_nhds hA.self_of_nhds⟩,
    K.defined_affine_nhds hC.self_of_nhds⟩, K.defined_affine_nhds hE.self_of_nhds⟩,
    fun Φ h1 => ?_⟩
  convert (h1.comp t (hasDerivAt_pow 2 t)).const_mul 2⁻¹ using 1
  · rfl
  rw [hm, K.pow_int, K.pow_int, he]
  push_cast
  field_simp

theorem rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_real : rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_complex : rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule001XPowerTimesThreeQuadraticBinomialPowersSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.conditions rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.body rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.result rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Ho1, Hg1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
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
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * b * g * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * g * (p + 1) = 2 * a * b * g * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H1)) (hn1)
  have hn3 : 2 * a * b * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * (p + 1) = 2 * a * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (hn1)
  refine ⟨⟨⟨H9, hp2.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H11⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_06Rule005XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction` where the denominators of the result are not zero. -/
def rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate : CalculusRule := {rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
  id := rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.conditions rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.body
        rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.result rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨Ho1, Ho2, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := g * x) (e := m + -1 * 1) (r := P.pow (g * x) m * (g
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := g * x) (e := m + -1 * 1 + -1) (r := P.pow (g * x) m * ((g
      * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ 2) q) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := g * x) (e := m + -1 * 2) (r := P.pow (g * x) m * ((g
      * x) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H9 (by linear_combination h)
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 2 * b * (b * c + -1 * a * d) * (p + 1) ≠ 0 := by
    rw [show 2 * b * (b * c + -1 * a * d) * (p + 1) = (-2) * (a * d - b * c) * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨⟨hp7.1, hp2.1⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination g * h)
  have hn5 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn6 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_real : rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_complex : rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_02_06Rule006XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
