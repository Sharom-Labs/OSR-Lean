module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
import OSR.Toolkit.IntegerPowerProducts
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate : CalculusRule := {rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting with
  id := rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting.id ++ "Nondegenerate", conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)), .gt (.var "p") (.int (0))] ++ [.ne (.var "c") (.int 0), .ne (.var "d") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_weightedRecurrenceStep_real :
    WeightedRecurrenceStep FieldInterpretation.real rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.conditions rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.body rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.integrals[0].2 (.int 1) := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have rel := gs rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate,rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at rel
  have uc := gs rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate,rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at uc
  have ud := gs rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.conditions[3] (by exact List.getElem_mem ..)
  project [rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate,rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at ud
  have pos := gs rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate,rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,Condition.Holds] at pos
  rcases hm : intValue? (env "m") with _|jm
  · project [rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate,rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hm] at source
  rcases hp : intValue? (env "p") with _|jp
  · project [rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate,rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hm,hp] at source
  have hprev : intValue? (env "p" + -1)=some (jp-1) := (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hp];push_cast;ring)
  have jpPos : 0<jp := by exact_mod_cast (show (0:ℝ)<(jp:ℝ) by rwa [←(intValue?_eq_some_iff _ _).1 hp])
  project [rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate,rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting,assignmentWithUAndX,Defined,eval,im,i2,FieldInterpretation.real,hm,hp,hprev] at source ⊢
  have fac : ((env "a")+(env "b")*z^2)=((env "c")+(env "d")*z)*((env "a")*(env "c")⁻¹+(env "b")*(env "d")⁻¹*z) := by
    simpa only [zero_mul,add_zero] using quadratic_eq_mul_linear_of_root (env "a") 0 (env "b") (env "c") (env "d") z uc ud (by linear_combination rel)
  have val := Section01_01_02_08.real_zpow_div_factor_eq (z^jm) _ _ _ jp jpPos (by grind) fac
  have align : (env "b")*z*(env "d")⁻¹=(env "b")*(env "d")⁻¹*z := by ring
  rw [align]
  grind

theorem rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_holds_real_integer_exponents : rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.Holds .real := rewriting_holds_of_weighted_recurrence rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_weightedRecurrenceStep_real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerPOfAPlusBTimesXSquared
  _root_.OSR.Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared _root_.OSR.Toolkit.variableTimesPowerMOfE _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #52: `(a + b x^2) / (c + d x) = a / c + b x / d` when `b c^2 + a d^2 = 0`. -/
theorem rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.conditions rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.body
      rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.result rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, -, hc, hd⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hL⟩ := hF
  have hL0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [K.pow_add_neg_one p hA0]
  have factor : a + b * t ^ 2 = (c + d * t) * (a * c⁻¹ + b * t * d⁻¹) := by
    field_simp
    linear_combination -t * hrel
  generalize P.pow (a + b * t ^ 2) p = U
  have hB0 : a * c⁻¹ + b * t * d⁻¹ ≠ 0 := right_ne_zero_of_mul (factor ▸ hA0)
  rw [factor]
  generalize a * c⁻¹ + b * t * d⁻¹ = B at *
  generalize c + d * t = C at *
  field_simp

theorem rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_holds_real : rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_holds_complex : rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction.conditions rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction.body rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction.result rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, hq2, H1, H2, H3, H4⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = (-(k1 : 𝕜) - 1) / 2 := by linear_combination (1 / 2) * hq2
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := ((-(k1 : 𝕜) - 1) / 2) + 1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) ((-(k1 : 𝕜) - 1) / 2) * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) (e := ((-(k1 : 𝕜) - 1) / 2) + 1 + -1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) ((-(k1 : 𝕜) - 1) / 2)) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 2 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn3 : 2 * (-(b * c ^ 2) / d ^ 2) * d * ((-(k1 : 𝕜) - 1) / 2) * (c + d * x) ≠ 0 := by
    rw [show 2 * (-(b * c ^ 2) / d ^ 2) * d * ((-(k1 : 𝕜) - 1) / 2) * (c + d
        * x) = (((k1 : 𝕜) + 1) * b * c ^ 2 * (c + d * x)) / (d) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn2) (H2)) (pow_ne_zero _ H3)) (H7))
        (H4)
  have hn4 : 2 * d * ((-(k1 : 𝕜) - 1) / 2) ≠ 0 := by
    rw [show 2 * d * ((-(k1 : 𝕜) - 1) / 2) = (-1) * d * ((k1 : 𝕜) + 1) by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn2)
  refine ⟨⟨hp5.1, H6⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ((-(k1 : 𝕜) - 1) / 2) = X1 at *
  generalize x ^ k1 = X2 at *
  generalize eD1 : c + d * x = D1 at *
  have hm0 : -(k1 : 𝕜) - 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_real : rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_complex : rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule053XPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction.conditions rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction.body rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction.result rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, Ho2, H1, H2, H3, H4⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by ring) (rfl)
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz1)
  have hp3 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (k1 - 2) = x ^ k1
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H5) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 1 + -1) (r := x ^ k1
      * (x ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz2)
  have hp5 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1 * 2) (r := x ^ k1
      * (x ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : p ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn3 : 2 * b * p * (c + d * x) ≠ 0 := by
    rw [show 2 * b * p * (c + d * x) = 2 * b * p * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn2)) (H7)
  have hn4 : 2 * d ^ 2 * p ≠ 0 := by
    rw [show 2 * d ^ 2 * p = 2 * p * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (pow_ne_zero _ H4)
  refine ⟨⟨hp6.1, H6⟩, ⟨⟨⟨hp2.1, hp3.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X1 at *
  generalize x ^ k1 = X2 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_real : rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_complex : rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule054XPowerTimesQuadraticBinomialPowerOverLinearReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_complex : rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting, rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate]) (by simp)
    rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_real : rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting, rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate]) (by simp)
    rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting_holds_real_integer_exponents : rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting, rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate]) (by simp)
    rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewritingNondegenerate_holds_real_integer_exponents
