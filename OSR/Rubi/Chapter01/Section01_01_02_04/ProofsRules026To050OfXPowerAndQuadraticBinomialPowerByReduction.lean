module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_02_04.PowerRecurrenceConditionTransport
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.BinomialConditions
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.conditions rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.body rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.result rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : ((env "b"*env "c")+(((-1):K)*env "a"*env "d"))≠0 := by
    have h := guards (rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion,Condition.Holds,Defined,eval,i2] using h
  try simp at guard
  constructor
  · intro i mem
    simplifyExpr [rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at h ⊢
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨h.1,h.2.2⟩
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2,assignmentWithIntegralValues,guard]
    · have h := ((h1.const_mul ((env "b"*(((env "b"*env "c")+(((-1):K)*env "a"*env "d"))⁻¹)))).add (h2.const_mul (((-1):K)*(env "d"*(((env "b"*env "c")+(((-1):K)*env "a"*env "d"))⁻¹)))))
      have source0 := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at source0
      obtain ⟨_,ha,hb⟩ := source0
      convert h using 1
      · funext z
        simplifyExpr [rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2,assignmentWithIntegralValues]
      · simplifyExpr [rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2]
        generalize eqA : env "a" + env "b"*t^2 = A at ha ⊢
        generalize eqB : env "c" + env "d"*t^2 = B at hb ⊢
        generalize eqD : env "b"*env "c"+ -(env "a"*env "d") = D at guard ⊢
        field_simp [ha,hb,guard]
        subst A B D
        ring

theorem rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion_holds_real_integer_exponents : rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.Holds .real := rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws_integer_exponents _

theorem rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion_holds_complex_integer_exponents : rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.Holds .complex := rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws_integer_exponents _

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

theorem rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion_holds_real_with_heads_integer_exponents_aux   : ReductionHolds FieldInterpretation.real "x" rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.conditions rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.body rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.result rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hm : intValue? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm] at hs
  have vm := (intValue?_eq_some_iff _ _).1 hm
  have sm : intValue? (env "m"+(-2:ℝ))=some (jm+(-2:ℤ)) := (intValue?_eq_some_iff _ _).2 (by rw [vm];push_cast;ring)
  have det : env "b"*env "c" + -(env "a"*env "d") ≠ 0 := by
    have tmp := guards (rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Condition.Holds,Defined,eval,i2,im,FieldInterpretation.real] from tmp
  have lb : 2 ≤ env "m" := by
    have tmp := guards (rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.conditions[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Condition.Holds,Defined,eval,i2,im,FieldInterpretation.real] at tmp
    rcases tmp with h | h <;> linarith
  have lower : 2≤jm := by exact_mod_cast (show (2:ℝ)≤jm by rwa [←vm])
  constructor
  · intro j mem
    esimp [rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,sm,assignmentWithIntegralValues,det]
    · have h := (h1.const_mul (((-1:ℝ)*(env "a")*((env "e")^2)*((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((env "c")*((env "e")^2)*((((env "b")*(env "c"))+((-1:ℝ)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,sm] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,sm,assignmentWithIntegralValues]
      · esimp [rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hm,sm]
        rw [Toolkit.zpow_eq_zpow_add_neg_two_mul (env "e"*t) jm lower]
        obtain ⟨_,ha,hb⟩ := hs
        generalize eA : env "a"+env "b"*t^2 = A at ha ⊢
        generalize eB : env "c"+env "d"*t^2 = B at hb ⊢
        generalize eD : env "b"*env "c" + -(env "a"*env "d") = detVal at det ⊢
        field_simp [ha,hb,det]
        subst A B detVal
        ring

theorem rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion_holds_real_integer_exponents : rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.Holds .real := rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion_holds_real_with_heads_integer_exponents_aux

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi1124r49` with the condition `a ≠ 0`. -/
def rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction with
    id := rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.4 #49: raising `m` by 2. -/
theorem rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate.conditions
      rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate.body
        rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate.result
      rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate, rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 2) = P.pow (e * t) m * (e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) (m + 2) = W4 at *
  generalize P.pow (e * t) m = W5 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate_holds_real : rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate_holds_complex : rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm _root_.OSR.Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm _root_.OSR.Rubi.rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm
  _root_.OSR.Rubi.rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution _root_.OSR.Toolkit.bNonzeroOrMOneCondition
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #49: partial fractions, lowering the exponent of `e x`. -/
theorem rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.conditions rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.body
      rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.result rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hr, -, -⟩ := hcs
  obtain ⟨hX, hD⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_neg_two hx
  have he := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  have hA := hz.mono fun x h => (Or.inl h.1 : _ ∨ P.powDefined (a + b * x ^ 2) (-1))
  have hC := hz.mono fun x h => (Or.inl h.2 : _ ∨ P.powDefined (c + d * x ^ 2) (-1))
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl hr, ?_⟩⟩
  convert (h1.const_mul (-(a * e ^ 2 * (b * c + -(a * d))⁻¹))).add
    (h2.const_mul (c * e ^ 2 * (b * c + -(a * d))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_two m hX0]
  generalize P.pow (e * t) m = X
  generalize hs : b * c + -(a * d) = s at hr ⊢
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hs, ← hzA, ← hzC]
  ring

theorem rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion_holds_real : rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion_holds_complex : rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #50: partial fractions. -/
theorem rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.conditions rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.body
      rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.result rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hr := hcs
  obtain ⟨hX, hD⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  have hA := hz.mono fun x h => (Or.inl h.1 : _ ∨ P.powDefined (a + b * x ^ 2) (-1))
  have hC := hz.mono fun x h => (Or.inl h.2 : _ ∨ P.powDefined (c + d * x ^ 2) (-1))
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl hr, ?_⟩⟩
  convert (h1.const_mul (b * (b * c + -(a * d))⁻¹)).add
    (h2.const_mul (-(d * (b * c + -(a * d))⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize P.pow (e * t) m = X
  generalize hs : b * c + -(a * d) = s at hr ⊢
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hs, ← hzA, ← hzC]
  ring

theorem rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion_holds_real : rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion_holds_complex : rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule050XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.conditions rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.body rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.result rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, Hg1, -, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨H7, H8⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hz2 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : a ^ (k1 - 1) = a ^ k1
      * a⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := -1 * a) (e := 2 * (k1 : 𝕜) * 2⁻¹ + -1 * 1) (r := (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ * (a ^ k1 * a⁻¹)) (k1 - 1) (mul_ne_zero (by norm_num) (H3))
      (by push_cast; ring) (by
      rw [show -1 * a = (-1 : 𝕜) * a by ring, mul_zpow, hz2, hz3])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz4 : b ^ (k1 + 1) = b ^ k1
      * b := zpow_eq_of_exponent_shift (n := k1) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := b) (e := 2 * (k1 : 𝕜) * 2⁻¹ + 1) (r := b ^ k1 * b) (k1 + 1) (H4)
      (by push_cast; ring) (hz4)
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := b) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := b ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz5 : x ^ (2 * k1 - 2) = (x ^ k1) ^ 2
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1 * 2) (r := (x ^ k1) ^ 2 * (x ^ 2)⁻¹) (2
      * k1 - 2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz5)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * (b ^ k1 * b) * (p + 1) ≠ 0 := by
    rw [show 2 * (b ^ k1 * b) * (p + 1) = 2 * b ^ k1 * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k1 H4))) (H4)) (hn1)
  refine ⟨⟨hp3.1, ⟨⟨⟨hp6.1, hp7.1⟩, hp2.1⟩, (L.pow.ne_zero _ _ H8)⟩, hp2.1⟩, ⟨⟨⟨hp2.1, hp3.1⟩,
      hp4.1, hn2⟩, hp4.1, hn2⟩, ?_⟩
  have hx1 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx3 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize x ^ k1 = X2 at *
  generalize (-1 : 𝕜) ^ k1 = X3 at *
  generalize a ^ k1 = X4 at *
  generalize b ^ k1 = X5 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.conditions rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.body rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.result rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, Ho2, -, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨H7, H8⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (hz1)
  have hz2 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : a ^ (k1 - 1) = a ^ k1
      * a⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := -1 * a) (e := 2 * (k1 : 𝕜) * 2⁻¹ + -1 * 1) (r := (-1 : 𝕜) ^ k1
      * (-1 : 𝕜)⁻¹ * (a ^ k1 * a⁻¹)) (k1 - 1) (mul_ne_zero (by norm_num) (H3))
      (by push_cast; ring) (by
      rw [show -1 * a = (-1 : 𝕜) * a by ring, mul_zpow, hz2, hz3])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz4 : b ^ (k1 + 1) = b ^ k1
      * b := zpow_eq_of_exponent_shift (n := k1) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := b) (e := 2 * (k1 : 𝕜) * 2⁻¹ + 1) (r := b ^ k1 * b) (k1 + 1) (H4)
      (by push_cast; ring) (hz4)
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := b) (e := 2 * (k1 : 𝕜) * 2⁻¹) (r := b ^ k1) k1 (H4)
      (by ring) (rfl)
  have hz5 : x ^ (2 - 2 * k1) = ((x ^ k1) ^ 2)⁻¹
      * x ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) (-2) 2 (by ring)
          (by simp only [zpow_neg, zpow_ofNat])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (2 * (k1 : 𝕜)) + 2) (r := ((x ^ k1) ^ 2)⁻¹
      * x ^ 2) (2 - 2 * k1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz5)
  have hz6 : x ^ (-(2 * k1)) = ((x ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7)
      (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (2 * (k1 : 𝕜))) (r := ((x ^ k1) ^ 2)⁻¹) (-(2
      * k1)) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz6)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * (b ^ k1 * b) * (p + 1) ≠ 0 := by
    rw [show 2 * (b ^ k1 * b) * (p + 1) = 2 * b ^ k1 * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k1 H4))) (H4)) (hn1)
  refine ⟨⟨⟨hp1.1, hp3.1⟩, ⟨⟨hp6.1, hp2.1, hp7.1⟩, (L.pow.ne_zero _ _ H8)⟩, hp2.1, hp8.1⟩,
      ⟨⟨⟨hp2.1, hp3.1⟩, hp4.1, hn2⟩, hp4.1, hn2⟩, ?_⟩
  have hx1 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx3 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize x ^ k1 = X2 at *
  generalize (-1 : 𝕜) ^ k1 = X3 at *
  generalize a ^ k1 = X4 at *
  generalize b ^ k1 = X5 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.conditions rubi01_01_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.body rubi01_01_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.result rubi01_01_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H10, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H6) (H3)) (H2)⟩,
      mul_ne_zero (H6) (H2)⟩, ?_⟩
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : m + 2 * p + 3 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule029XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction with
  id := "integration.rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m:32"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions.conditions rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions.body rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions.result rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions, rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨H4, H5, hn1⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have H2 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by simp [h])
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : 2 * a * b ^ 2 * e * (p + 1) ≠ 0 := by
    rw [show 2 * a * b ^ 2 * e * (p + 1) = 2 * a * e * (p + 1) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H2)) (hn1))
        (pow_ne_zero _ H5)
  have hn3 : 2 * a * b ^ 2 * (p + 1) ≠ 0 := by
    rw [show 2 * a * b ^ 2 * (p + 1) = 2 * a * (p + 1) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)) (pow_ne_zero _ H5)
  refine ⟨⟨H8, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.conditions rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.body rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.result rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "p" (by simp [rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction])
      simp [List.Subset, rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions, rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction])
    (rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions_holds_real : rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions.HoldsForAllExponents .real := rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions_holds_complex : rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction_holds_real : rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.HoldsForAllExponents .real := rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction_holds_complex : rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule032XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.conditions rubi01_01_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.body rubi01_01_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.result rubi01_01_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 3) (r := P.pow (e * x) m * (e * x) ^ 3) 1 3 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 3 + -1) (r := P.pow (e * x) m * (e
      * x) ^ 2) 1 2 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H10, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H6) (pow_ne_zero _ (H3))) (H2)⟩,
      mul_ne_zero (H6) (H2)⟩, ?_⟩
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : m + 2 * p + 5 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction_holds_real : rubi01_01_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.HoldsForAllExponents .real := rubi01_01_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction_holds_complex : rubi01_01_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule033XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction_holds_complex : rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction, rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate]) (by simp)
    rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction_holds_real : rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction, rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate]) (by simp)
    rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate_holds_real.off_all_cuts_real
