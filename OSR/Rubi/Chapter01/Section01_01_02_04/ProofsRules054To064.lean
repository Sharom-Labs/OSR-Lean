module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BinomialConditions
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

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

theorem rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws_integer_exponents [CharZero K] (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.conditions rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.body rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.result rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  rcases hm : I.toInt? (env "m") with _|jm
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm] at hs
  have vm := (I.toInt?_eq _ _).1 hm
  have sm : I.toInt? (env "m"+(-2:K))=some (jm+(-2:ℤ)) := (I.toInt?_eq _ _).2 (by rw [vm];push_cast;ring)
  have det : env "b"*env "c" + -(env "a"*env "d") ≠ 0 := by
    have tmp := guards (rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Condition.Holds,Defined,eval,i2,im] from tmp
  have bounds : env "m"=2 ∨ env "m"=3 := by
    have tmp := guards (rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.conditions[1]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Condition.Holds,Defined,eval,i2,im] from tmp
  have lower : 2≤jm := by
    rcases bounds with b|b
    · have h : jm=2 := by exact_mod_cast (vm.symm.trans b)
      omega
    · have h : jm=3 := by exact_mod_cast (vm.symm.trans b)
      omega
  constructor
  · intro j mem
    esimp [rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm,sm] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm,sm] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm,sm,assignmentWithIntegralValues,det]
    · have h := (h1.const_mul (((-1:K)*(env "a")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹)))).add (h2.const_mul (((env "c")*((((env "b")*(env "c"))+((-1:K)*(env "a")*(env "d")))⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm,sm] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm,sm,assignmentWithIntegralValues]
      · esimp [rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion,Defined,eval,im,i2,i3,i4,hm,sm]
        rw [Toolkit.zpow_eq_zpow_add_neg_two_mul t jm lower]
        obtain ⟨_,ha,hb⟩ := hs
        generalize eA : env "a"+env "b"*t^2 = A at ha ⊢
        generalize eB : env "c"+env "d"*t^2 = B at hb ⊢
        generalize eD : env "b"*env "c" + -(env "a"*env "d") = detVal at det ⊢
        field_simp [ha,hb,det]
        subst A B detVal
        ring

theorem rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_holds_real_integer_exponents : rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.Holds .real := rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws_integer_exponents _

theorem rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_holds_complex_integer_exponents : rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.Holds .complex := rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws_integer_exponents _

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.4 #82: rewriting as the same integral. -/
theorem rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluated.conditions
      rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluated.body rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluated.result
      rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluated_holds_real : rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule064XPowerTimesTwoQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm _root_.OSR.Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm _root_.OSR.Rubi.rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm
  _root_.OSR.Rubi.rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution _root_.OSR.Toolkit.bNonzeroOrMOneCondition
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #62: partial fractions, lowering the exponent of `x`. -/
theorem rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.conditions rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.body
      rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.result rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hr, -⟩ := hcs
  obtain ⟨hX, hD⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_neg_two hx
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  have hA := hz.mono fun x h => (Or.inl h.1 : _ ∨ P.powDefined (a + b * x ^ 2) (-1))
  have hC := hz.mono fun x h => (Or.inl h.2 : _ ∨ P.powDefined (c + d * x ^ 2) (-1))
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl hr, ?_⟩⟩
  convert (h1.const_mul (-(a * (b * c + -(a * d))⁻¹))).add
    (h2.const_mul (c * (b * c + -(a * d))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_two m hX0]
  generalize P.pow (t) m = X
  generalize hs : b * c + -(a * d) = s at hr ⊢
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hs, ← hzA, ← hzC]
  ring

theorem rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_holds_real : rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_holds_complex : rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_04Rule055XSquaredOverTwoSqrtsOfQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule055XSquaredOverTwoSqrtsOfQuadraticBinomialExpansion.conditions rubi01_01_02_04Rule055XSquaredOverTwoSqrtsOfQuadraticBinomialExpansion.body rubi01_01_02_04Rule055XSquaredOverTwoSqrtsOfQuadraticBinomialExpansion.result rubi01_01_02_04Rule055XSquaredOverTwoSqrtsOfQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule055XSquaredOverTwoSqrtsOfQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hn1 : I.root (c + d
      * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 2) 2 * h)
  refine ⟨⟨⟨H6, H7, hn1⟩, ⟨H6, H7⟩, H8⟩, ⟨H3, H3⟩, ?_⟩
  have hn3 : I.root (a + b
      * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (c + d * x ^ 2) 2 * h)
  have hs1 := L.root_sq _ H6
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize I.root (c + d * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi01_01_02_04Rule055XSquaredOverTwoSqrtsOfQuadraticBinomialExpansion_holds_real : rubi01_01_02_04Rule055XSquaredOverTwoSqrtsOfQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_04Rule055XSquaredOverTwoSqrtsOfQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_04Rule055XSquaredOverTwoSqrtsOfQuadraticBinomialExpansion_holds_complex : rubi01_01_02_04Rule055XSquaredOverTwoSqrtsOfQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule055XSquaredOverTwoSqrtsOfQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReduction.conditions rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReduction.body rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReduction.result rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, -, -, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hn1 : 0 ^ 2 - 4 * c * d ≠ 0 := by
    rw [show 0 ^ 2 - 4 * c * d = (-4) * c * d by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)
  have hn2 : c + d * x ^ 2 ≠ 0 := fun h => E.quadratic c 0 d x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2
      * (c + d * x ^ 2)) 1 (L.root_pow _ _ H7 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) = I.root (c + d * x ^ 2) 2 * (c + d
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hn3)) (hn2)
  have hn5 : b * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show b * I.root (c + d * x ^ 2) 2 = b * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero H7 hn3))
  have hn6 : I.root (a + b
      * x ^ 2) 2 ≠ 0 := fun h => H8 (by linear_combination I.root (c + d * x ^ 2) 2 * h)
  have hn7 := L.ne_zero_of_root_ne_zero H6 hn6
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  refine ⟨⟨H6, Or.inr hp1.1, hn4⟩, ⟨⟨⟨H6, H7, hn5⟩, H3⟩, fun _ => hn8, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hn3)
  have hs1 := L.root_sq _ H6
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) + X2 ^ 2) + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReduction_holds_real : rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReduction_holds_complex : rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule054XSquaredOverTwoSqrtsOfQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
