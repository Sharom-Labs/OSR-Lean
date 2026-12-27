module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
public import OSR.Toolkit.QuadraticBinomialReductionCopies
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_03.Lemmas.CubeRootQuadraticArctanhForm
import OSR.Toolkit.Algebraic
import OSR.Toolkit.BinomialPowerRecurrences
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion_holds_of_laws_integer_exponents  (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion.conditions rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion.body rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion.result rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : env "b"*env "c" + -(env "a"*env "d") ≠ 0 := by
    have H := guards (rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion,Condition.Holds,Defined,eval,i2] using H
  constructor
  · intro j mem
    simplifyExpr [rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i4] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i4] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues,guard]
    · have h := (h1.const_mul (((env "b")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((-1):K)*((env "d")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      simplifyExpr [rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i4] at hs
      convert h using 1
      · funext z
        simplifyExpr [rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i4,assignmentWithIntegralValues]
      · simplifyExpr [rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i4]
        obtain ⟨ha,hb⟩ := hs
        generalize eA : env "a" + env "b"*t^2 = A at ha ⊢
        generalize eB : env "c" + env "d"*t^2 = B at hb ⊢
        generalize eD : env "b"*env "c" + -(env "a"*env "d") = det at guard ⊢
        field_simp [ha,hb,guard]
        subst A B det
        ring

theorem rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion_holds_real_integer_exponents : rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion.Holds .real := rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion_holds_of_laws_integer_exponents _

theorem rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion_holds_complex_integer_exponents : rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion.Holds .complex := rubi01_01_02_03Rule024OneOverTwoQuadraticBinomialsExpansion_holds_of_laws_integer_exponents _

end

section
open OSR OSR.Calculus

def rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate : CalculusRule := {rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy with
  id := "integration.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate"
  conditions := rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy.conditions ++ [.ne (.var "b") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.x rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.conditions rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.body rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.result rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.integrals := by
  intro env gs t source
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have st := source.self_of_nhds
  rcases hp : I.toInt? (env "p") with _ | j
  · project [rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy,Defined,eval,assignmentWithIntegralValues,two,neg,hp] at st
  have pj := (I.toInt?_eq _ _).1 hp
  have denom := gs rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy,Condition.Holds,Defined,eval,neg] at denom
  have bn := gs rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy,Condition.Holds,Defined,eval,neg] at bn
  have step : I.toInt? (env "p"+1)=some (j+1) := (I.toInt?_eq ..).2 (by rw [pj];push_cast;ring)
  constructor
  · intro i hi
    have eq : i = ("I1",rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy,Defined,eval,assignmentWithIntegralValues,two,neg,hp,denom,bn,step] at hv ⊢
    grind
  · intro Φ slopes
    have sl := slopes rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.integrals[0] (by exact List.getElem_mem ..)
    project [rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy,Defined,eval,assignmentWithIntegralValues,two,neg,hp,denom,bn,step] at sl
    constructor
    · filter_upwards [source] with v hv
      project [rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy,Defined,eval,assignmentWithIntegralValues,two,neg,hp,denom,bn,step] at hv ⊢
      grind
    · project [rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate,rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy,Defined,eval,assignmentWithIntegralValues,two,neg,hp,denom,bn,step] at st ⊢
      have der := Toolkit.hasDerivAt_quadratic_zpow_reduction (env "a") (env "b") (env "c") (env "d") t j bn (by simpa [←pj] using denom) st (Φ "I1") sl
      simpa [pj] using der

theorem rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.Holds .real := rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_of_laws_integer_exponents .real

theorem rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.Holds .complex := rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_of_laws_integer_exponents .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.3 #20: reducing `c + d x^2` to a constant. -/
theorem rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.conditions rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.body
      rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.result rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hp, hb⟩ := hcs
  have hF0 := K.ne_zero _ _ hF.self_of_nhds
  have hFi := hF.mono fun x h => K.defined_add_one h
  refine ⟨hF, fun Φ h1 => ⟨⟨hFi, Or.inl ⟨hb, hp⟩⟩, ?_⟩⟩
  refine (((((hasDerivAt_id' t).const_mul d).mul (Toolkit.hasDerivAt_pow_even_quadratic K hFi.self_of_nhds)).mul_const
    _).add (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one p hF0]
  generalize hs : 2 * p + 3 = s at hp ⊢
  generalize hz : a + b * t ^ 2 = z at hF0 ⊢
  field_simp
  subst hz hs
  ring

theorem rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_real : rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_complex : rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex_integer_exponents : rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReduction, rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy]) (by simp)
    rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReduction, rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy]) (by simp)
    rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReduction, rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy]) (by simp)
    rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real_integer_exponents : rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReduction, rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy]) (by simp)
    rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction.conditions rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction.body rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction.result rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, Ho1, -, H2, H3, H4, H5, H6⟩ := hc
  have H7 : p + 1 ≠ 0 := fun h => by
    obtain rfl : p = -1 := by linear_combination h
    rcases Ho1 with h1 | ⟨k, hk⟩
    · exact O.combination _ _ _ _ 1 0 0 (by decide) h1 h1 (by push_cast; ring)
    · have h2 : ((2 * k + 1 : ℤ) : 𝕜) = 0 := by push_cast; linear_combination (-2) * hk
      have h3 : 2 * k + 1 = 0 := by exact_mod_cast h2
      omega
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨hp1.1, ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (H7)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (H7)⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real : rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex : rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_03Rule019QuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Keep the printed expression, ask for a value of `a^(1/3)`, and leave out the cuts of the inverse tangents. -/
def rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.conditions ++ [.defined (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))]
  offCutComplex := [.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .add (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x")) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x")) (.pow (.app2 .add (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.int (-1)))) (.int 2))]
  description := "Cube-root antiderivative with c = -3 a d/b, off the cuts of its inverse tangents" }

def rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  cube_root_quadratic_arctanh_form_holds_away_from_branch_cuts rfl rfl rfl rfl rfl rfl rfl

/-- 1.1.2.3 #25 fails over ℝ at `a = b = d = 1`, `c = -3`: the integrand is defined near `x = 0`, and the printed result
divides by `x`. -/
theorem rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_real : ¬rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsForAllExponents .real :=
  mt (·.off_all_cuts_real) (cube_root_quadratic_arctanh_form_not_holds_real rfl rfl rfl rfl rfl)

/-- 1.1.2.3 #25 fails over ℂ at `a = b = d = 1`, `c = -3`: the integrand is defined near `x = 0`, and the printed result
divides by `x`. -/
theorem rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_off_all_cuts : ¬rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsOffAllCuts .complex :=
  cube_root_quadratic_arctanh_form_not_holds_complex rfl rfl rfl rfl rfl

end

end OSR.Rubi
