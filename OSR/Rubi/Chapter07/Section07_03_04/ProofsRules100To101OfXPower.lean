module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules097To107WithPowersOfXAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolicTangent

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction_holds_real_integer_exponents : rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.conditions rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.body rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.result rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.integrals
  intro env gs t source
  have g0 := gs _ (show rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.conditions[0]! ∈ rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.conditions by simp [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction])
  norm_num [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0
  have g1 := gs _ (show rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.conditions[1]! ∈ rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.conditions by simp [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction])
  norm_num [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g1
  have g2 := gs _ (show rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.conditions[2]! ∈ rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.conditions by simp [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction])
  norm_num [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g2
  have EE : (env "e")=-((env "c")^2*(env "d")) := by linarith
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  have hm1 : intValue? (env "m" + (1))=some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (2))=some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hp,hm,hm1,hm2] at hs
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have hp1 : intValue? (env "p" + (-1))=some (p+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [ep];push_cast;ring)
  have bm : m < -1 := by exact_mod_cast (show (m:ℝ) < -1 by rwa [←em])
  have NZ : (env "m")+1 ≠ 0 := by linarith
  have bp : 0 < p := by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←ep])
  have point (z:ℝ) (h:Defined FieldInterpretation.real (Function.update env "x" z) rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hm,hm1,hm2,hp,hp1] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have lo : -1 < (env "c"*z)⁻¹ := by rw [mul_inv_rev];tauto
    have hi : (env "c"*z)⁻¹ < 1 := by rw [mul_inv_rev];tauto
    have h := Toolkit.hasDerivAt_artanh_inv_and_ne_zero line ct lo hi
    have denEq : 1-(env "c"*z)^2=1 + -((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at h
    exact ⟨hc,hz,h.1,h.2⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have pos : 0 < ((env "d")+(env "e")*t^2) := by
    have hs := source.self_of_nhds
    norm_num [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hm,hm1,hm2,hp,hp1,Real.sqrt_ne_zero] at hs
    grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at pos
  have hf : (env "f")≠0 := by
    have hs := source.self_of_nhds
    norm_num [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hm,hm1,hm2,hp,hp1] at hs
    grind
  have nzW := mul_ne_zero hf ht
  have hr := (Real.sqrt_pos.mpr pos).ne'
  have sq := Real.sq_sqrt pos.le
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hm,hm1,hm2,hp,hp1,NZ,hd,hc,hf,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hm1,hm2,hp,hp1,NZ,hd,hc,hf,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.integrals[0]! ∈ rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.integrals by simp [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction])
    have s2 := slopes _ (show rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.integrals[1]! ∈ rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.integrals by simp [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction])
    norm_num [rubi07_03_04Rule100XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hm1,hm2,hp,hp1] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have wSlope := (hasDerivAt_id' t).const_mul (env "f")
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t qSlope
    have w1 := (hasDerivAt_zpow (m+1) ((env "f")*t) (Or.inl nzW)).comp t wSlope
    have first := ((w1.mul rt).mul aP).mul_const ((env "d")*(env "f")*((env "m")+1))⁻¹
    have ans := (first.add (s1.const_mul (-(env "b")*(env "c")*(env "p")*((env "f")*((env "m")+1))⁻¹))).add (s2.const_mul ((env "c")^2*((env "m")+2)*((env "f")^2*((env "m")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←em,←ep]
      have wA := zpow_add_one₀ nzW m
      have wB := zpow_add_one₀ nzW (m+1)
      rw [show m+2=(m+1)+1 by ring,wB,wA]
      simp only [show m+1 + -1=m by ring]
      generalize ((env "f")*t)^m = U
      have a1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) p (by omega)
      simp only [sub_eq_add_neg] at a1
      rw [a1]
      generalize ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))^(p + -1) = R
      generalize hS : Real.sqrt ((env "d")+(env "e")*t^2) = S at sq hr ⊢
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE] at sq ⊢
      field_simp [hc,ht,den,NZ,hd,hf,hr]
      ring_nf
      rw [sq]
      ring_nf
      have D : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [D]
      ring

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.conditions rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.body rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.result rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = variableC, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, ⟨k2, hi1⟩, -, ⟨k3, rfl⟩, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : q = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  have hz1 : x ^ (k3 - 2) = x ^ k3
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (L.pow.ne_zero _ _ H7) 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := (k3 : 𝕜) + -1 * 2) (r := x ^ k3
      * (x ^ 2)⁻¹) (k3 - 2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) ((k2 : 𝕜) / 2)
      * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : -(variableC ^ 2 * d) ≠ 0 := by
    rw [show -(variableC ^ 2 * d) = (-1) * d * variableC ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (pow_ne_zero _ H5)
  refine ⟨⟨⟨⟨hp3.1, hp4.1⟩, H9, hp2.1⟩, ⟨hp3.1, H8⟩, H9, hp2.1⟩, ⟨hn2, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) ((k2 : 𝕜) / 2) = X2 at *
  generalize x ^ k3 = X3 at *
  generalize (a + X1 * b) ^ k1 = X4 at *
  field_simp
  ring

theorem rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_real : rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.HoldsForAllExponents .real := rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansionCopyFrom07_03_01_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.conditions rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.body rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.result rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = variableC, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, ⟨k2, hi1⟩, -, ⟨k3, rfl⟩, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : q = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  have hz1 : x ^ (k3 - 2) = x ^ k3
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (L.pow.ne_zero _ _ H7) 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := (k3 : 𝕜) + -1 * 2) (r := x ^ k3
      * (x ^ 2)⁻¹) (k3 - 2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) ((k2 : 𝕜) / 2)
      * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : -(variableC ^ 2 * d) ≠ 0 := by
    rw [show -(variableC ^ 2 * d) = (-1) * d * variableC ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (pow_ne_zero _ H5)
  refine ⟨⟨⟨⟨hp3.1, hp4.1⟩, H9, hp2.1⟩, ⟨hp3.1, H8⟩, H9, hp2.1⟩, ⟨hn2, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) ((k2 : 𝕜) / 2) = X2 at *
  generalize x ^ k3 = X3 at *
  generalize (a + X1 * b) ^ k1 = X4 at *
  field_simp
  ring

theorem rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion_holds_real : rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.HoldsForAllExponents .real := rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion_holds_complex : rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
