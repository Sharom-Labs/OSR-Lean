module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_03_10.ProofsTangentDoubleAngleWithoutAffineDivisor -- shake: keep (proof discovery)
import OSR.Toolkit.ExponentialForm
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.UndefinedResults

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate : CalculusRule := { rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction with
  id := "integration.rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate"
  conditions := rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction.conditions ++ [.ne (.var "d") (.int 0)] }

theorem Section04_03_10.linear_over_square_of_linear_in_tangent_identity {a b d f R T C S : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hr : R ≠ 0) (hD : a+b*T ≠ 0) (hc : C ≠ 0) (iso : a^2+b^2=0)
    (circle : S^2+C^2=1) (tangent : T*C=S) :
    -(-(d*d*(a+b*T) + d*R*(b*(1/C^2*f))) / (d*R*(a+b*T))^2) +
      (f/(b*d))*((C^2-S^2)*R⁻¹) - (f/(a*d))*((2*S*C)*R⁻¹) = (R^2*(a+b*T))⁻¹ := by
  have cancel : (a*(C^2-S^2)-b*(2*S*C))*((a+b*T)*C)^2 = -a*b^2 := by
    rw [add_mul,mul_assoc b T C,tangent]
    grobner
  field_simp [ha,hb,hd,hr,hD,hc]
  grobner

theorem rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.conditions rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.body rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.result rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.integrals
  intro env guards t source
  let a := env "a"
  let b := env "b"
  let d := env "d"
  let f := env "f"
  let R (v : ℂ) := env "c"+d*v
  let u (v : ℂ) := env "e"+f*v
  let D (v : ℂ) := a+b*Complex.tan (u v)
  have iso : a^2+b^2=0 := by
    have g := guards _ (show rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.conditions[0]! ∈ rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction])
    simpa [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,Condition.Holds,Defined,eval,FieldInterpretation.complex,a,b] using g
  have hd : d ≠ 0 := by
    have g := guards _ (show rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.conditions[1]! ∈ rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction])
    simpa [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,Condition.Holds,Defined,eval,FieldInterpretation.complex,d] using g
  have dom (z : ℂ) (hz : Defined FieldInterpretation.complex (Function.update env "x" z) rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.body) :
      Complex.cos (u z) ≠ 0 ∧ R z ≠ 0 ∧ D z ≠ 0 := by
    norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,Defined,eval,FieldInterpretation.complex] at hz
    exact ⟨hz.1,hz.2.1,hz.2.2⟩
  obtain ⟨hc,hr,hD⟩ := dom t source.self_of_nhds
  have ha : a ≠ 0 := by
    intro h; rw [h] at iso; simp at iso; simp [D,h,iso] at hD
  have hb : b ≠ 0 := by
    intro h; rw [h] at iso; simp at iso; exact ha iso
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      simpa [Defined,eval,FieldInterpretation.complex,R,d] using (dom v hv).2.1
  · filter_upwards [source] with v hv
    obtain ⟨hC,hR,hW⟩ := dom v hv
    norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues]
    tauto
  · have h1 := slopes _ (show rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.integrals[0]! ∈ rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.integrals by simp [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction])
    have h2 := slopes _ (show rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.integrals[1]! ∈ rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.integrals by simp [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction])
    have dbl (v : ℂ) : 2*env "e"+2*env "f"*v = 2*u v := by dsimp [u,f]; ring
    norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,eval,FieldInterpretation.complex,dbl] at h1 h2
    have hfun : (fun v => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.integrals.map Prod.fst) Φ "x" v) rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.result) =
        fun v => -(d*R v*D v)⁻¹ + f/(b*d)*Φ "osrIntegral1" v - f/(a*d)*Φ "osrIntegral2" v := by
      funext v
      norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,eval,FieldInterpretation.complex,assignmentWithIntegralValues,R,D,u,a,b,d,f,div_eq_mul_inv]
      ring
    rw [hfun]
    have dr : HasDerivAt R d t := by simpa [R] using ((hasDerivAt_id' t).const_mul d).const_add (env "c")
    have du : HasDerivAt u f t := by simpa [u] using ((hasDerivAt_id' t).const_mul f).const_add (env "e")
    have dd := (((Complex.hasDerivAt_tan hc).comp t du).const_mul b).const_add a
    have deriv := (((((dr.const_mul d).mul dd).inv (mul_ne_zero (mul_ne_zero hd hr) hD)).neg).add (h1.const_mul (f/(b*d)))).sub (h2.const_mul (f/(a*d)))
    apply deriv.congr_deriv
    have ht : Complex.tan (u t)*Complex.cos (u t) = Complex.sin (u t) := by rw [Complex.tan_eq_sin_div_cos]; field_simp
    have alt := Section04_03_10.linear_over_square_of_linear_in_tangent_identity (f:=f) ha hb hd hr hD hc iso (Complex.sin_sq_add_cos_sq _) ht
    rw [Complex.cos_two_mul',Complex.sin_two_mul]
    norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,eval,FieldInterpretation.complex]
    rw [mul_inv_rev] at alt
    convert alt using 1
    ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

noncomputable def Section04_03_10.sampleWithBImaginaryUnit (s : String) : ℂ :=
  if s = "b" then Complex.I else if s = "a" ∨ s = "c" then 1 else 0

/-- counterexample: The source denominator is 1 and the result divides by d=0. -/
theorem rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction_not_holds_complex_integer_exponents : ¬ rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction.Holds .complex := by
  apply SourceComplex.not_holds_of_antiderivRec_result_undefined rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction rfl Section04_03_10.sampleWithBImaginaryUnit (0:ℂ)
  · intro j hj
    simp only [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> rfl
  · norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, Section04_03_10.sampleWithBImaginaryUnit, Condition.Holds, Defined, eval, FieldInterpretation.complex, Complex.I_sq]
  · filter_upwards with w
    norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, Section04_03_10.sampleWithBImaginaryUnit, Condition.Holds, Defined, eval, FieldInterpretation.complex, Complex.I_sq]
  · intro Φ
    norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, Section04_03_10.sampleWithBImaginaryUnit, Condition.Holds, Defined, eval, FieldInterpretation.complex, Complex.I_sq, assignmentWithIntegralValues]

/-- counterexample: The source denominator is 1 and the result divides by d=0. -/
theorem rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction_not_holds_complex_integer_exponents : ¬ rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction.Holds .complex := by
  apply SourceComplex.not_holds_of_antiderivRec_result_undefined rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction rfl Section04_03_10.sampleWithBImaginaryUnit (0:ℂ)
  · intro j hj
    simp only [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> rfl
  · norm_num [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, Section04_03_10.sampleWithBImaginaryUnit, Condition.Holds, Defined, eval, FieldInterpretation.complex, Complex.I_sq]
  · filter_upwards with w
    norm_num [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, Section04_03_10.sampleWithBImaginaryUnit, Condition.Holds, Defined, eval, FieldInterpretation.complex, Complex.I_sq]
  · intro Φ
    norm_num [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, Section04_03_10.sampleWithBImaginaryUnit, Condition.Holds, Defined, eval, FieldInterpretation.complex, Complex.I_sq, assignmentWithIntegralValues]

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_10Rule010LinearPowerOverLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule010LinearPowerOverLinearInTanReduction.conditions rubi04_03_10Rule010LinearPowerOverLinearInTanReduction.body rubi04_03_10Rule010LinearPowerOverLinearInTanReduction.result rubi04_03_10Rule010LinearPowerOverLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_10Rule010LinearPowerOverLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_10Rule010LinearPowerOverLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e,
      env "f" = f at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := m + 2) (r := P.pow (c + d * x) m *
      (c + d * x) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * x) (e := m + 1) (r := P.pow (c + d * x) m *
      (c + d * x)) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * x) (e := m + 2 + -1) (r := P.pow (c + d * x) m *
      (c + d * x)) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * x) (e := m + 1 + -1) (r := P.pow (c + d * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : m + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn3 : b * d ^ 2 * (m + 1) * (m + 2) ≠ 0 := by
    rw [show b * d ^ 2 * (m + 1) * (m + 2) = b * (m + 1) * (m + 2) * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (hn1)) (hn2)) (pow_ne_zero _ H2)
  have hn4 : d * (m + 1) * (a + b * I.tan (e + f * x)) ≠ 0 := by
    rw [show d * (m + 1) * (a + b * I.tan (e + f * x)) = (m + 1) * d * (a + b * I.tan
        (e + f * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H2)) (H8)
  have hn5 : a * d * (m + 1) ≠ 0 := by
    rw [show a * d * (m + 1) = a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  refine ⟨⟨hp2.1, H7, H8⟩, ⟨⟨⟨⟨hp1.1, hn3⟩, hp2.1, H7, hn4⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * x) m * f * (a + 2 * b * I.tan (e + f * x)) *
      (c + d * x)) / (a * b * d * (m + 1) * (a + b * I.tan (e + f * x)) ^ 2)) hq1 ?_
  have hn6 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : m + 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (c + d * x) m = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : m + 2 = D2 at *
  generalize eD3 : a + b * X2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_10Rule010LinearPowerOverLinearInTanReduction_holds_complex : rubi04_03_10Rule010LinearPowerOverLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_10Rule010LinearPowerOverLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem rubi04_03_10Rule013LinearPowerOverLinearInTanReduction_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.conditions rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.body rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.result rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_10Rule013LinearPowerOverLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_10Rule013LinearPowerOverLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hab, hm, d0, a0, b0, f0⟩ := hc
  obtain ⟨hP, hT, hW⟩ := hF
  have ι0 : (a * b⁻¹) ^ 2 = -1 := by field_simp; linear_combination hab
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I (a * b⁻¹) (e + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H ι0 _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp 2 (2 * a * b⁻¹ * (e + f * x)) (by push_cast; ring)
  have c1 := L.fn.tan_ne _ hT
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => c1 (by rw [c0]; field_simp; linear_combination h)
  have core : a + b * I.tan (e + f * x) = 2 * a * (X0 ^ 2 + 1)⁻¹ := by
    rw [L.fn.tan_eq, s0, c0]
    field_simp
    ring
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hm1 : m + 1 ≠ 0 := fun h => hm ⟨-1, by push_cast; linear_combination h⟩
  refine ⟨⟨hP, b0⟩, ⟨⟨L.pow.defined_add_one hP, ⟨a0, d0⟩, hm1⟩, a0⟩, ?_⟩
  rw [add_sub_cancel_right, x0, core]
  field_simp
  ring

/-- This reduction uses no extra heads. -/
def rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.heads : List HeadSemantics := []

/-- Instance: `a = i`, `b = c = d = f = 1`, `e = 0` and `m = 1/2`, near `x = 0`. -/
theorem rubi04_03_10Rule013LinearPowerOverLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.heads rubi04_03_10Rule013LinearPowerOverLinearInTanReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.heads], fun E _ =>
    rubi04_03_10Rule013LinearPowerOverLinearInTanReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E)⟩

private theorem rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.conditions rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.body rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.result rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  have hab : a ^ 2 + b ^ 2 = 0 := by tauto
  have a0 : a ≠ 0 := by tauto
  have b0 : b ≠ 0 := by tauto
  have hT : I.tanDefined (e + f * x) := by tauto
  have ι0 : (a * b⁻¹) ^ 2 = -1 := by field_simp; linear_combination hab
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I (a * b⁻¹) (e + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H ι0 _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp 2 (2 * a * b⁻¹ * (e + f * x)) (by push_cast; ring)
  have c1 := L.fn.tan_ne _ hT
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => c1 (by rw [c0]; field_simp; linear_combination h)
  have core : a + b * I.tan (e + f * x) = 2 * a * (X0 ^ 2 + 1)⁻¹ := by
    rw [L.fn.tan_eq, s0, c0]
    field_simp
    ring
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  have d1 : I.cos (2 * e + 2 * f * x) = (X0 ^ 2 + (X0 ^ 2)⁻¹) * 2⁻¹ := by
    rw [show 2 * e + 2 * f * x = 2 * (e + f * x) by ring, L.fn.cos_two, s0]
    field_simp
    linear_combination (-(X0 ^ 2 - 1) ^ 2) * hab
  have d2 : I.sin (2 * e + 2 * f * x) = -(a * b⁻¹) * (X0 ^ 2 - (X0 ^ 2)⁻¹) * 2⁻¹ := by
    rw [show 2 * e + 2 * f * x = 2 * (e + f * x) by ring, L.fn.sin_two, s0, c0]
    field_simp
    ring
  have hcore : (2 * a)⁻¹ + I.cos (2 * e + 2 * f * x) * (2 * a)⁻¹ + I.sin (2 * e + 2 * f * x) * (2 * b)⁻¹ = (a + b * I.tan (e + f * x))⁻¹ := by
    have coeff : -(a * b⁻¹) * (2 * b)⁻¹ = (2 * a)⁻¹ := by
      field_simp
      linear_combination -hab
    rw [d1, d2, core]
    simp only [mul_assoc] at coeff ⊢
    -- Collect the coefficients of the two exponential terms.
    rw [show -(a * b⁻¹) * ((X0 ^ 2 - (X0 ^ 2)⁻¹) * (2⁻¹ * (2 * b)⁻¹)) =
        (X0 ^ 2 - (X0 ^ 2)⁻¹) * 2⁻¹ * (2 * a)⁻¹ by
      calc
        _ = (X0 ^ 2 - (X0 ^ 2)⁻¹) * 2⁻¹ * (-(a * b⁻¹) * (2 * b)⁻¹) := by ring
        _ = _ := by rw [← mul_assoc, ← coeff]; ring]
    simp only [mul_inv, inv_inv, zpow_ofNat]
    ring_nf <;> rfl
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by tauto
  have hb0 : a + b * I.tan (e + f * x) ≠ 0 := by rw [core]; exact mul_ne_zero (mul_ne_zero two a0) (inv_ne_zero D0)
  rw [hcore, show -(j : 𝕜) = ((-j : ℤ) : 𝕜) by push_cast; ring]
  refine ⟨⟨hF.1, by tauto, L.pow.int_defined _ _ (inv_ne_zero hb0)⟩, ?_⟩
  rw [L.pow.pow_int, L.pow.pow_int, inv_zpow, zpow_neg, inv_inv]

/-- This rewriting uses no extra heads. -/
def rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.heads : List HeadSemantics := []

/-- Instance: `a = i`, `b = c = d = f = 1`, `e = 0`, `m = −1` and `n = −1`, near `x = 0`. -/
theorem rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.heads rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.heads], fun E _ =>
    rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E)⟩

end OSR.Rubi
