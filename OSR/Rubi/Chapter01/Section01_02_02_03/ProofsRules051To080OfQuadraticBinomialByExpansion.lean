module

public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To114AndUnreleasedRules092To099AndVersion4_16Rules007To042
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_02_02_03.Lemmas
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SquareRadicand
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.TrinomialProducts

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

end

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

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 350000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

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

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.3 #28: rewriting as the same integral. -/
theorem rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluated.conditions
      rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluated.body rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluated.result
      rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluated_holds_real : rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluated_holds_complex : rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_02_03Rule053QuadraticBinomialTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #29: rewriting as the same integral. -/
theorem rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluated.conditions
      rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluated.body rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluated.result
      rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluated_holds_real : rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluated_holds_complex : rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_02_03Rule054QuadraticBinomialTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.2.3 #70: splitting into two integrals. -/
theorem rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions
      rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansion.result
      rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  rubi01_02_02_03Rule070QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

/-- 1.2.2.3 #71: splitting into two integrals. -/
theorem rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansion.conditions
      rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansion.result
      rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  rubi01_02_02_03Rule071QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.3 #r1223c79: the square root of the quartic is a product of two square roots. -/
theorem rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_real : rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.conditions
    rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.body rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.result
      rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, real_pow_defined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, real_root_defined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hd, -, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => quartic_factors_pos_and_sqrt_mul_eq hc hd h
  have hr : (0 : ℝ) ≤ b ^ 2 + -(4 * a * c) := hd.le
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

/-- 1.2.2.3 #r1223c80: the square root of the quartic is a product of two square roots. -/
theorem rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_real : rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.conditions
    rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.body rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.result
      rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, real_pow_defined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, real_root_defined_two_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨-, ha, hc⟩ := hcs
  have hp : ∀ᶠ x in 𝓝 t, 0 < a + c * x ^ 4 :=
    h2.mono fun x h => Toolkit.pos_of_sqrt_ne_zero (right_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h))
  have hs := hp.mono fun x h => Section01_02_02_03.sqrt_factors_mul_eq_sqrt_quartic_binomial hc ha h
  have hr : (0 : ℝ) ≤ -(a * c) := by nlinarith
  have hc' : 0 < √(-c) := Real.sqrt_pos.2 (by linarith)
  refine ⟨⟨⟨⟨hr, hs.mono fun x h => h.1.le⟩, hr, hs.mono fun x h => h.2.1.le⟩, ?_⟩,
    fun Φ i => ⟨by linarith, ?_⟩⟩
  · filter_upwards [hs, h2] with x h h'
    exact Or.inl ⟨⟨left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h'),
      (Real.sqrt_pos.2 h.1).ne'⟩, (Real.sqrt_pos.2 h.2.1).ne'⟩
  refine (i.const_mul _).congr_deriv ?_
  have he := hs.self_of_nhds.2.2
  have s0 := (Real.sqrt_pos.2 hp.self_of_nhds).ne'
  have d0 := left_ne_zero_of_mul (Toolkit.base_ne_zero_of_neg_one_power (fun h => mul_ne_zero h.1 h.2) h2.self_of_nhds)
  rw [mul_assoc (d + e * t ^ 2), he]
  field_simp

theorem rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion.conditions rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion.body rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion.result rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨ha, h1⟩, hr⟩ := hc
  obtain ⟨hW, hW0⟩ := hF
  refine ⟨⟨⟨hW, hW0⟩, ⟨ha, h1⟩, hW, hW0⟩,
    ⟨⟨⟨ha, h1⟩, ⟨ha, h1⟩, hr⟩, ⟨ha, h1⟩, hr⟩, ?_⟩
  generalize I.root (-1 * c * a⁻¹) 2 = r at *
  generalize I.root (a + c * x ^ 4) 2 = W at *
  field_simp
  ring

theorem rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_real : rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_complex : rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_02_03Rule051QuadraticBinomialOverSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, -, H3, -, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H10, H11⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H10 (by push_cast; ring)
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ k1 = (a + b * x ^ 2 + c * x ^ 4) ^ k1 := rfl
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * (a + b
      * x ^ 2 + c * x ^ 4) ^ k1) k1 H10
      (by ring) (by rw [hb1])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hz1 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ (k1 + 1) = (a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1 * (a * e ^ 2 - b * d * e + c
      * d ^ 2) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 * (a * e ^ 2 - b * d * e + c
      * d ^ 2)) (k1 + 1) (H2)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, hz1])
  have hz2 : e ^ (2 * k1 + 2) = (e ^ k1) ^ 2
      * e ^ 2 := zpow_eq_of_exponent_shift (n := k1) H9 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) + 1 / 2) + 1) (r := (e ^ k1) ^ 2 * e ^ 2) (2
      * k1 + 2) (H9)
      (by push_cast; ring) (hz2)
  have hz3 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 + 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c
      * x ^ 4)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))) (H11)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))⟩, ⟨⟨hp3.1, hp4.1⟩, hp2.1⟩,
      H11⟩, ⟨⟨hp2.1, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H9))) (pow_ne_zero _ (H9))⟩, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H9))) (pow_ne_zero _ (H9))⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H9)
  have hx2 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_02_03Rule075QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, ⟨k1, hi1⟩, -, H2, -, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H8, H9⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H8 (by push_cast; ring)
  have hb1 : (a + c * x ^ 4) ^ k1 = (a + c * x ^ 4) ^ k1 := rfl
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * (a + c * x ^ 4) ^ k1) k1 H8
      (by ring) (by rw [hb1])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hz1 : (a * e ^ 2 + c * d ^ 2) ^ (k1 + 1) = (a * e ^ 2 + c * d ^ 2) ^ k1 * (a * e ^ 2 + c
      * d ^ 2) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := (a
      * e ^ 2 + c * d ^ 2) ^ k1 * (a * e ^ 2 + c * d ^ 2)) (k1 + 1) (H1)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, hz1])
  have hz2 : e ^ (2 * k1 + 2) = (e ^ k1) ^ 2
      * e ^ 2 := zpow_eq_of_exponent_shift (n := k1) H7 2 2 (by ring) (by simp only [zpow_ofNat])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) + 1 / 2) + 1) (r := (e ^ k1) ^ 2 * e ^ 2) (2
      * k1 + 2) (H7)
      (by push_cast; ring) (hz2)
  have hz3 : (a + c * x ^ 4) ^ (k1 + 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := (a + c
      * x ^ 4) ^ k1 * (a + c * x ^ 4)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))) (H9)
  refine ⟨⟨⟨hr1, hn2⟩, ⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨hp3.1, hp4.1⟩, hp2.1⟩, H9⟩,
      ⟨⟨hp2.1, hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (H7))⟩,
      hp3.1, mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H7))) (pow_ne_zero _ (H7))⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H7)
  have hx2 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize (a + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(c * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_02_03Rule076QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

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

theorem rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_02_03Rule064SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_02_02_03Rule068SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule068SqrtQuarticTrinomialOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule068SqrtQuarticTrinomialOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule068SqrtQuarticTrinomialOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule068SqrtQuarticTrinomialOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_03Rule068SqrtQuarticTrinomialOverQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, -, H4, H5, H6, H7, H8⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H9, H10⟩ := hF
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : (b) ^ 2 - 4 * (a) * (c) ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hr1 : a + b * x ^ 2 + c
      * x ^ 4 ≠ 0 := L.even_quartic_radicand_ne_zero (a := a) (b := b) (c := c) (f := fun y => a + b
      * y ^ 2 + c * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H4 hn2
  have hn3 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero H9 hr1)) (H10)
  refine ⟨⟨⟨H9, hn3⟩, H9, (L.root_ne_zero H9 hr1)⟩, ⟨pow_ne_zero _ (H8), pow_ne_zero _ (H8)⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero H9 hr1)
  have hs1 := L.root_sq _ H9
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule068SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule068SqrtQuarticTrinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule068SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_02_03Rule068SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule068SqrtQuarticTrinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_02_03Rule068SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_02_02_03Rule069SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule069SqrtQuarticBinomialOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule069SqrtQuarticBinomialOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule069SqrtQuarticBinomialOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule069SqrtQuarticBinomialOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_03Rule069SqrtQuarticBinomialOverQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, -, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H7, H8⟩ := hF
  have hr1 : a + c * x ^ 4 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := c) 3 (f := fun y => a + c * y ^ 4)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H3 H4
  have hn1 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hr1)) (H8)
  refine ⟨⟨⟨H7, hn1⟩, H7, (L.root_ne_zero H7 hr1)⟩, ⟨pow_ne_zero _ (H6), pow_ne_zero _ (H6)⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero H7 hr1)
  have hs1 := L.root_sq _ H7
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  obtain rfl : a = -(c * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule069SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule069SqrtQuarticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule069SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_02_03Rule069SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule069SqrtQuarticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_02_03Rule069SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate : CalculusRule := {rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
  id := rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p"))
      (.app2 .mul (.int 2) (.var "q"))) (.int 1)) (.int 0)]}

/-- The heads `rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.heads : List HeadSemantics := rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads

theorem rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.conditions
        (undefinedAtZerosOf rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.excluded) rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.result
        rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, List.cons_append, List.nil_append, undefinedAtZerosOf, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨H1, H2, ⟨k1, rfl⟩, Ho1, H3, H4, H5, H6, H7, H8, H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1 - 3) = (x ^ k1) ^ 2
      * (x ^ 3)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H9 2 (-3) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 3) (r := (x ^ k1) ^ 2 * (x ^ 3)⁻¹) (2
      * k1 - 3) (H9)
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (a + b
      * x ^ 2 + c * x ^ 4) p * (a + b * x ^ 2 + c * x ^ 4)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : x ^ (2 * k1 - 4) = (x ^ k1) ^ 2
      * (x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H9 2 (-4) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 3 + -1) (r := (x ^ k1) ^ 2
      * (x ^ 4)⁻¹) (2 * k1 - 4) (H9)
      (by push_cast; ring) (hz2)
  have hp6 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2 + c * x ^ 4) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 4) (r := (x ^ k1) ^ 2 * (x ^ 4)⁻¹) (2
      * k1 - 4) (H9)
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 2) = (x ^ k1) ^ 2
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H9 2 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 2) (r := (x ^ k1) ^ 2 * (x ^ 2)⁻¹) (2
      * k1 - 2) (H9)
      (by push_cast; ring) (hz3)
  have hz4 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H9 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2 * k1) (H9)
      (by push_cast; ring) (hz4)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨H12, ⟨⟨hp1.1, hp2.1, hp7.1⟩, hp2.1, hp8.1⟩, hp2.1, hp9.1⟩, ⟨⟨⟨⟨hp2.1, hp3.1⟩, hp4.1⟩,
      mul_ne_zero (H7) (H10)⟩, mul_ne_zero (H7) (H10)⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize (d + e * x ^ 2) ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize x ^ k1 = X4 at *
  generalize eD1 : 4 * p + 2 * (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.heads rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.heads, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.heads rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate.heads, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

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
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.heads rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate.heads, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + -1 * 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  have hd0 : 4 * c * P.pow (e) (2 * p) ≠ 0 := (mul_ne_zero (mul_ne_zero (by norm_num) hf0) hz1)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hT2]
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + -1 * 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  field_simp
  ring

theorem rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule072QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz1 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hT2]
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule073QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  have hd0 : P.pow (e) (2 * p) * (c * d ^ 2 + -1 * a * e ^ 2) ≠ 0 := (mul_ne_zero hz1 hf0)
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hT2]
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + c * x ^ 4) p = W at *
  generalize I.root (a + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : c * d ^ 2 + -1 * a * e ^ 2 = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule074QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  have hu0 : a + c * x ^ 4 ≠ 0 := by
    refine L.radicand (fun y => a + c * y ^ 4) _ x
      (((hasStrictDerivAt_pow 4 x).const_mul c).const_add a) (hN.mono fun y hy => hy.1) fun h0 h' => ?_
    have ha : a ≠ 0 := by tauto
    rcases mul_eq_zero.1 h' with h | h
    · exact ha (by simpa [h] using h0)
    · have hx : x = 0 := by simpa using h
      exact ha (by simpa [hx] using h0)
  obtain ⟨h2, hD⟩ := hN.self_of_nhds
  obtain ⟨he, ⟨⟨ha, h1⟩, hE⟩⟩ := hc
  have hr0 := L.root_ne_zero h2 hu0
  have hr1 := L.root_sq _ h2
  have hs1 := L.root_sq _ h1
  have hDr := mul_ne_zero hD hr0
  have hek := mul_ne_zero he hE
  have hr3 : I.root (a + c * x ^ 4) 2 = (a + c * x ^ 4) * (I.root (a + c * x ^ 4) 2)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff hr0, ← sq, hr1]
  clear hN hu0
  refine ⟨by tauto, by tauto, ?_⟩
  refine Eq.trans ?_ (congrArg (· * (d + e * x ^ 2)⁻¹) hr3.symm)
  clear hr3 hr1 hDr hek h2
  generalize I.root (a + c * x ^ 4) 2 = r at *
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1 h1
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : e + -1 * d * q = N at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_02_03Rule067SqrtQuarticBinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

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

theorem rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_02_03Rule066SqrtQuarticTrinomialOverQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex
    fun a b c x ha _ => Section01_02_02_03.complex_quartic_ne_zero_of_eventually_rootDefined a b c x ha

end


section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Use the absolute values only in the two new factor radicands. -/
def rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm : CalculusRule := { rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1)))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1)))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))) (.int 2))) (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  description := "RUBI 1.2.2.3 #90, with absolute values" }

def rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = c = 1`, `d = e = 1`, near `x = 2`. -/
theorem rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm, rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewriting] at hc ⊢
  read_real at hc ⊢
  simp only [show ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) from fun z => Real.rpow_natCast z 2,
    show ∀ z : ℝ, z ^ (4 : ℝ) = z ^ (4 : ℕ) from fun z => Real.rpow_natCast z 4] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc ⊢
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by assumption
  have c0 : c ≠ 0 := by assumption
  have hD : 0 ≤ b ^ 2 + -1 * 4 * a * c := by assumption
  have hq := Real.sq_sqrt hD
  generalize √(b ^ 2 + -1 * 4 * a * c) = q at *
  obtain ⟨n1, n2, fac⟩ := quartic_unit_factors a0 c0 hq
  refine ⟨(√|a|)⁻¹, .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  have hR : √(a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by first | assumption | (apply right_ne_zero_of_mul; assumption)
  have hT := Real.sqrt_ne_zero'.1 hR
  obtain ⟨p1, p2, hK⟩ := sqrt_abs_mul_sqrt_abs_mul_inv_sqrt_of_pos (fac x) hT
  have r1 := (Real.sqrt_pos.2 p1).ne'
  have r2 := (Real.sqrt_pos.2 p2).ne'
  have p1 := p1.le
  have p2 := p2.le
  refine ⟨?_, ?_, hK, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto)
  · rw [← hK]
    have hcancel : √|1 + 2 * c * x ^ 2 * (b + -1 * q)⁻¹| * √|1 + 2 * c * x ^ 2 * (b + q)⁻¹| * (√(a + b * x ^ 2 + c * x ^ 4))⁻¹ * (√|1 + 2 * c * x ^ 2 * (b + -1 * q)⁻¹| * √|1 + 2 * c * x ^ 2 * (b + q)⁻¹|)⁻¹ = (√(a + b * x ^ 2 + c * x ^ 4))⁻¹ := by
      rw [mul_comm _ (√(a + b * x ^ 2 + c * x ^ 4))⁻¹, mul_assoc, mul_inv_cancel₀ (mul_ne_zero r1 r2), mul_one]
    simp only [mul_inv] at hcancel ⊢
    have heq := congrArg (fun z : ℝ => ((d + e * x ^ 2)) * z) hcancel
    linear_combination heq

/-- Keep the printed formula and avoid the cuts of the two new radicands. -/
def rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1))))), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))]
  description := "Even quartic square-root factorization away from the two new cuts" }

def rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = 1`, `c = -1`, `d = e = 1`, near `x = 1/2`. -/
theorem rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have rootD := complex_root_two_defined_iff E
  have K := L.pow
  have p4 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 4 = z ^ 4 := by simpa using K.pow_int z 4
  have hF := hF.self_of_nhds
  simp only [rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts, rubi01_02_02_03Rule052QuadraticBinomialOverSqrtQuarticTrinomialRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [K.pow_neg_one, K.pow_two, p4, rootD] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc hF ⊢
  obtain ⟨a0, c0, _, hD⟩ := hc
  have hq := L.root_sq _ ((rootD _).2 hD)
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  obtain ⟨n1, n2, fac⟩ := quartic_unit_factors a0 c0 hq
  casesm* _ ∧ _
  have hR : I.root (a + b * t ^ 2 + c * t ^ 4) 2 ≠ 0 := by first | assumption | exact right_ne_zero_of_mul (by assumption)
  have hW : I.rootDefined (a + b * t ^ 2 + c * t ^ 4) 2 := (rootD _).2 (by assumption)
  have w0 : a + b * t ^ 2 + c * t ^ 4 ≠ 0 := fun z => hR ((pow_eq_zero_iff two_ne_zero).1 ((L.root_sq _ hW).trans z))
  refine ⟨⟨⟨.of_forall fun v => ?_, hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv n1 (mul_ne_zero two_ne_zero c0)⟩,
    .of_forall fun v => ?_, hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv n2 (mul_ne_zero two_ne_zero c0)⟩, fun ⟨s1, s2⟩ => ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial
  · repeat' apply And.intro
    all_goals first | assumption | trivial
  have hU : I.rootDefined (1 + 2 * c * t ^ 2 * (b + -1 * q)⁻¹) 2 := (rootD _).2 (.inl s1)
  have hV : I.rootDefined (1 + 2 * c * t ^ 2 * (b + q)⁻¹) 2 := (rootD _).2 (.inl s2)
  have r1 := (L.root_sq_eq_and_root_ne_zero ⟨hU, Complex.slitPlane_ne_zero s1⟩).2.2.2
  have r2 := (L.root_sq_eq_and_root_ne_zero ⟨hV, Complex.slitPlane_ne_zero s2⟩).2.2.2
  refine ⟨?_, ?_, L.hasDerivAt_root_product_div_root_eq_zero a0
    (hasDerivAt_quartic_unit_factor c _ t) (hasDerivAt_quartic_unit_factor c _ t)
    (hasDerivAt_even_quartic a b c t) hU hV hW w0 fac, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *; tauto)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *; tauto)
  · have hcancel (A B W : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) : A * B * W⁻¹ * (A * B)⁻¹ = W⁻¹ := by
      rw [mul_comm _ W⁻¹, mul_assoc, mul_inv_cancel₀ (mul_ne_zero hA hB), mul_one]
    have heq := congrArg (fun z : ℂ => ((d + e * t ^ 2)) * z) (hcancel _ _ (I.root (a + b * t ^ 2 + c * t ^ 4) 2) r1 r2)
    simp only [mul_inv] at heq ⊢
    linear_combination heq

end

end OSR.Rubi
