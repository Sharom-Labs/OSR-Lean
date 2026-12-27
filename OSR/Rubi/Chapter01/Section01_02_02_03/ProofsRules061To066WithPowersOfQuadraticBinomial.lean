module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules028To063OfQuadraticBinomialTimesOrOverSqrtQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules064To076OfQuarticPowerOverQuadraticBinomial
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.QuadraticRadicands
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SquareRadicand

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion_reductionHolds_real  : ReductionHolds FieldInterpretation.real "x" rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have rel : env "c"*env "d"^2 + -(env "a"*env "e"^2) = 0 := by
    have tmp := guards (rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Condition.Holds,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] from tmp
  have delta : env "c"*env "d"^2 + env "a"*env "e"^2≠0 := by
    have tmp := guards (rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Condition.Holds,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] from tmp
  have srcNonneg : ∀ᶠ z in 𝓝 t, 0 ≤ env "a"+env "c"*z^4 := by
    filter_upwards [source] with z h
    esimp [rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] at h
    tauto
  have strict : ∀ᶠ z in 𝓝 t, env "e"≠0 ∧ 0 < env "a"+env "c"*z^4 := by
    filter_upwards [srcNonneg] with z hz
    exact Toolkit.e_ne_zero_and_quartic_binomial_pos rel delta hz
  have nz := strict.self_of_nhds.1
  constructor
  · intro j mem
    esimp [rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source,strict] with z h hp <;> esimp [rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] at h ⊢
    all_goals
      have rootNZ := (Real.sqrt_pos.mpr hp.2).ne'
      grind
  · intro Φ slopes
    have h1 := slopes (rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,assignmentWithIntegralValues,nz]
    · have h := (h1.const_mul (((-1:ℝ)*(env "c")*(((env "e")^2)⁻¹)))).add (h2.const_mul (((2:ℝ)*(env "a"))))
      have hs := source.self_of_nhds
      esimp [rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] at hs
      convert h using 1
      · funext z
        esimp [rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,assignmentWithIntegralValues]
      · esimp [rubi01_02_02_03Rule063SqrtQuarticBinomialOverQuadraticBinomialExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real]
        have hR := Real.sq_sqrt strict.self_of_nhds.2.le
        have rn := (Real.sqrt_pos.mpr strict.self_of_nhds.2).ne'
        have bn : env "d"+env "e"*t^2≠0 := by grind
        generalize eR : Real.sqrt (env "a"+env "c"*t^4) = R at hR rn ⊢
        generalize eB : env "d"+env "e"*t^2 = B at bn ⊢
        field_simp [nz,rn,bn]
        subst B
        linear_combination (env "e")^2*hR + rel

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨Hg1, H1, H2, -, H3, H4, H5, H6, H7⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H8, H9⟩ := hF
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => (L.root_of_pos _ Hg1).2 (by linear_combination -1 * h)
  have hn2 : (b) ^ 2 - 4 * (a) * (c) ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hr1 : a + b * x ^ 2 + c
      * x ^ 4 ≠ 0 := L.even_quartic_radicand_ne_zero (a := a) (b := b) (c := c) (f := fun y => a + b
      * y ^ 2 + c * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H3 hn2
  have hn4 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero H8 hr1)) (H9)
  refine ⟨⟨⟨(L.root_of_pos _ Hg1).1, H8, (L.root_ne_zero H8 hr1)⟩, ⟨(L.root_of_pos _ Hg1).1,
      (L.root_of_pos _ Hg1).1⟩, H8, hn4⟩, ⟨mul_ne_zero (by norm_num) (H7),
      mul_ne_zero (by norm_num) (H7)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx2 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero H8 hr1)
  have hs1 := L.root_sq _ H8
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate : CalculusRule := {rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction with
  id := rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p"))
      (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.heads : List HeadSemantics := rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads

theorem rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.conditions
        (undefinedAtZerosOf rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.body rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.excluded) rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.result
        rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, List.cons_append, List.nil_append, undefinedAtZerosOf, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨H1, ⟨k1, rfl⟩, Ho1, H2, H3, H4, H5, H6, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H3)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1 - 3) = (x ^ k1) ^ 2
      * (x ^ 3)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H7 2 (-3) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 3) (r := (x ^ k1) ^ 2 * (x ^ 3)⁻¹) (2
      * k1 - 3) (H7)
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + c * x ^ 4) (e := p + 1) (r := P.pow (a + c * x ^ 4) p * (a + c
      * x ^ 4)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (2 * k1 - 4) = (x ^ k1) ^ 2
      * (x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H7 2 (-4) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 3 + -1) (r := (x ^ k1) ^ 2
      * (x ^ 4)⁻¹) (2 * k1 - 4) (H7)
      (by push_cast; ring) (hz2)
  have hp6 := L.shift (v := a + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + c
      * x ^ 4) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 4) (r := (x ^ k1) ^ 2 * (x ^ 4)⁻¹) (2
      * k1 - 4) (H7)
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H7 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2 * k1) (H7)
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨H10, ⟨hp1.1, hp2.1, hp7.1⟩, hp2.1, hp8.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩,
      mul_ne_zero (H5) (H8)⟩, mul_ne_zero (H5) (H8)⟩, ?_⟩
  generalize P.pow (a + c * x ^ 4) p = X1 at *
  generalize (d + e * x ^ 2) ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 4 * p + 2 * (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.heads rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.heads, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.heads rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.heads, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `b ^ 2 - 4 a c ≠ 0` or `b c ≥ 0`: over `ℝ` the radicand is not `0` near a point where its square
root is defined. -/
theorem Section01_02_02_03.real_quartic_ne_zero_of_eventually_rootDefined (a b c x : ℝ) (ha : a ≠ 0)
    (h : b ^ 2 + -1 * 4 * a * c ≠ 0 ∨ FieldInterpretation.real.lt 0 (b * c) ∨ b * c = 0)
    (hd : ∀ᶠ y in 𝓝 x, FieldInterpretation.real.rootDefined (a + b * y ^ 2 + c * y ^ 4) 2) :
    a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
  refine InterpretationLawsNearPoint.real.radicand (fun y => a + b * y ^ 2 + c * y ^ 4) _ x
    ((((hasStrictDerivAt_pow 2 x).const_mul b).const_add a).add
      ((hasStrictDerivAt_pow 4 x).const_mul c)) hd fun h0 h' => ?_
  have h0 : a + b * x ^ 2 + c * x ^ 4 = 0 := h0
  have hx : x ≠ 0 := by rintro rfl; exact ha (by simpa using h0)
  have h2 : b + 2 * c * x ^ 2 = 0 := by
    have h3 : x * (b + 2 * c * x ^ 2) = 0 := by norm_num at h'; linear_combination h' / 2
    exact (mul_eq_zero.1 h3).resolve_left hx
  have h4 : a = c * x ^ 4 := by linear_combination h0 - x ^ 2 * h2
  have hc : c ≠ 0 := by rintro rfl; exact ha (by simpa using h4)
  have h5 : b * c = -(2 * (c * x) ^ 2) := by linear_combination c * h2
  have h6 : 0 < (c * x) ^ 2 := by positivity
  rcases h with h | h | h
  · exact h (by rw [h4]; linear_combination (b - 2 * c * x ^ 2) * h2)
  · have h : 0 < b * c := h
    linarith
  · linarith

/-- Over `ℂ` this holds for all `b` and `c`. -/
theorem Section01_02_02_03.complex_quartic_ne_zero_of_eventually_rootDefined (a b c x : ℂ) (ha : a ≠ 0)
    (hd : ∀ᶠ y in 𝓝 x, FieldInterpretation.complex.rootDefined (a + b * y ^ 2 + c * y ^ 4) 2) :
    a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
  intro h0
  have hx : x ≠ 0 := by rintro rfl; exact ha (by simpa using h0)
  by_cases h2 : b + 2 * c * x ^ 2 = 0
  · have h4 : a = c * x ^ 4 := by linear_combination h0 - x ^ 2 * h2
    have hc : c ≠ 0 := by rintro rfl; exact ha (by simpa using h4)
    have hw : HasStrictDerivAt (fun y : ℂ => y ^ 2 - x ^ 2) (((2 : ℕ) : ℂ) * x ^ (2 - 1)) x :=
      (hasStrictDerivAt_pow 2 x).sub_const (x ^ 2)
    refine ne_zero_of_eventually_rootDefined_mul_sq_complex hc hw (by simpa using hx) (hd.mono fun y hy => ?_)
      (sub_self _)
    have e : a + b * y ^ 2 + c * y ^ 4 = c * (y ^ 2 - x ^ 2) ^ 2 := by
      rw [h4]; linear_combination y ^ 2 * h2
    rwa [e] at hy
  · refine InterpretationLawsNearPoint.complex.radicand (fun y => a + b * y ^ 2 + c * y ^ 4) _ x
      ((((hasStrictDerivAt_pow 2 x).const_mul b).const_add a).add
        ((hasStrictDerivAt_pow 4 x).const_mul c)) hd (fun _ h' => ?_) h0
    have h3 : x * (b + 2 * c * x ^ 2) = 0 := by norm_num at h'; linear_combination h' / 2
    exact h2 ((mul_eq_zero.1 h3).resolve_left hx)

theorem rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (U : ∀ a b c x : 𝕜, a ≠ 0 →
      (b ^ 2 + -1 * 4 * a * c ≠ 0 ∨ I.lt 0 (b * c) ∨ b * c = 0) →
      (∀ᶠ y in 𝓝 x, I.rootDefined (a + b * y ^ 2 + c * y ^ 4) 2) → a + b * x ^ 2 + c * x ^ 4 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hu0 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := U a b c x (by tauto) (by tauto) (hN.mono fun y hy => hy.1)
  obtain ⟨h2, hD⟩ := hN.self_of_nhds
  obtain ⟨he, ⟨⟨ha, h1⟩, hE⟩, -⟩ := hc
  have hr0 := L.root_ne_zero h2 hu0
  have hr1 := L.root_sq _ h2
  have hs1 := L.root_sq _ h1
  have hDr := mul_ne_zero hD hr0
  have hek := mul_ne_zero he hE
  have hr3 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 = (a + b * x ^ 2 + c * x ^ 4) * (I.root (a + b * x ^ 2 + c * x ^ 4) 2)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hr0, ← sq, hr1]
  clear hN hu0 U
  refine ⟨by tauto, by tauto, ?_⟩
  refine Eq.trans ?_ (congrArg (· * (d + e * x ^ 2)⁻¹) hr3.symm)
  clear hr3 hr1 hDr hek h2
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = r at *
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1 h1
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : e + -1 * d * q = N at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real Section01_02_02_03.real_quartic_ne_zero_of_eventually_rootDefined

theorem rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_off_all_cuts : rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex
    fun a b c x ha _ => Section01_02_02_03.complex_quartic_ne_zero_of_eventually_rootDefined a b c x ha

end

end OSR.Rubi
