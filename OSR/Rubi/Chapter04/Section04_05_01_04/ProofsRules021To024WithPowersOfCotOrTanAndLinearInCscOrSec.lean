module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRules001To024
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.1.4 #21: rewriting as the same integral. -/
theorem rubi04_05_01_04Rule021CotPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule021CotPowerTimesPowerOfLinearInCscUnevaluated.conditions
      rubi04_05_01_04Rule021CotPowerTimesPowerOfLinearInCscUnevaluated.body rubi04_05_01_04Rule021CotPowerTimesPowerOfLinearInCscUnevaluated.result
      rubi04_05_01_04Rule021CotPowerTimesPowerOfLinearInCscUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_05_01_04Rule021CotPowerTimesPowerOfLinearInCscUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_05_01_04Rule021CotPowerTimesPowerOfLinearInCscUnevaluated_holds_real : rubi04_05_01_04Rule021CotPowerTimesPowerOfLinearInCscUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule021CotPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_01_04Rule021CotPowerTimesPowerOfLinearInCscUnevaluated_holds_complex : rubi04_05_01_04Rule021CotPowerTimesPowerOfLinearInCscUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule021CotPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingNondegenerate : CalculusRule := { rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewriting with
  id := rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.var "e") (.int 0))] }

theorem rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingNondegenerate.conditions rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingNondegenerate.body
        rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingNondegenerate.result rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingNondegenerate, rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b,
      env "n" = n at *
  have Ho1 := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hx1 : I.sin (c + d * x) ≠ 0 := (L.fn.cot_ne _ H1)
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show e * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹) = e * (I.cos (c + d * x) / I.sin
        (c + d * x)) by
        (generalize I.cos (c + d * x) = X2 at *; generalize I.sin
          (c + d * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hc1 : PowerHasValue P (e) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm1 : PowerHasValue P (I.sin (c + d * x) * (I.cos (c + d * x))⁻¹) m ((P.pow (e * (I.cos
      (c + d * x) * (I.sin (c + d * x))⁻¹)) m)⁻¹ * P.pow e m) := (Mo.mul (Mo.inv
      (PowerHasValue.of H2)) hc1).congr (by
      have hz0 : e ≠ 0 := hn1; have hz1 : I.cos (c + d * x) ≠ 0 :=
        (L.fn.sec_ne _ H3); have hz2 : I.sin (c + d * x) ≠ 0 := (L.fn.cot_ne _ H1); first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := I.sin (c + d * x) * (I.cos (c + d * x))⁻¹) (e := m) (r := (P.pow (e *
      (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹)) m)⁻¹ * P.pow e m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := e * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹)) (e := m + -1) (r :=
      P.pow (e * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹)) m * (e * (I.cos (c + d * x) * (I.sin
      (c + d * x))⁻¹))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := I.sin (c + d * x) * (I.cos (c + d * x))⁻¹) (e := m + -1) (r := (P.pow
      (e * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹)) m)⁻¹ * P.pow e m * (I.sin (c + d * x) *
      (I.cos (c + d * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H3, H4⟩, ⟨(L.fn.tan_of _ (L.fn.sec_ne _ H3)), hp1.1⟩, mul_ne_zero (inv_ne_zero
      ((L.pow_ne H2))) ((L.pow_ne hc1.1))⟩, ⟨⟨⟨H1, H2⟩, (L.fn.tan_of _ (L.fn.sec_ne _ H3)), hp1.1⟩,
      fun _ => FunctionHasDerivativeAt.cot L.fn H1 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _
      (L.fn.sec_ne _ H3)) rfl⟩, fun ψ => ?_⟩
  have hsd1 := S.scale (e) (e * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹)) _ Ho1 hn1 H2
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H2
  have hx2 : P.pow (e * (I.cos (c + d * x) * (I.sin (c + d * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow e m ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : I.cos (c + d * x) ≠ 0 := (L.fn.sec_ne _ H3)
  generalize I.sin (c + d * x) = X1 at *
  generalize I.cos (c + d * x) = X2 at *
  generalize P.pow (e * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (a + b * X2⁻¹) n = X4 at *
  generalize P.pow e m = X5 at *
  generalize X5 = X6 at *
  field_simp
  ring

theorem rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingNondegenerate_holds_real : rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_05_01_04Rule022CotPowerTimesPowerOfLinearInSecRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real .real

def rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingNondegenerate : CalculusRule := { rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewriting with
  id := rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add
      (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1))))) (.nint (.var "p"))), .or (.int
      (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int
      (-1))) (.pow (.int 2) (.int (-1))))) (.gt (.var "e") (.int 0)))] }

theorem rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingNondegenerate.conditions rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingNondegenerate.body
        rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingNondegenerate.result rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingNondegenerate, rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "p" = p, env "m" = m, env "a" = a,
      env "b" = b, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4, H5⟩ := hF
  have hp1 := L.shift (v := I.tan (c + d * x)) (e := p + -1) (r := P.pow (I.tan (c + d * x)) p *
      (I.tan (c + d * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hd1 : P.powDefined (e * P.pow (I.tan (c + d * x)) p) m := (show e * P.pow (I.tan
      (c + d * x)) p = e * P.pow (I.tan (c + d * x)) p by ring) ▸ H3
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (I.tan (c + d * x)) p * h)
  have hl1 : P.powDefined (e * I.tan (c + d * x)) (m * p) := Mo.powDefined_const_mul_of_nested_power H2 hd1 hn1 (fun ⟨u,
      hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + (0) * w + 0, by
      push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (0)) * hw⟩) (Ho1.imp (fun ⟨z,
        hz⟩ => ⟨1 * z + 0, by push_cast; linear_combination 1 * hz⟩) fun h => by
        simpa only [sub_eq_add_neg] using h) (Ho2.imp (fun ⟨z, hz⟩ => ⟨1 * z + 0,
          by push_cast; linear_combination 1 * hz⟩) fun h => by simpa only [sub_eq_add_neg] using h)
  have hp2 := L.shift (v := e * P.pow (I.tan (c + d * x)) p) (e := m + -1) (r := P.pow (e * P.pow
      (I.tan (c + d * x)) p) m * (e * P.pow (I.tan (c + d * x)) p)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := e * I.tan (c + d * x)) (e := m * p + -1) (r := P.pow (e * I.tan
      (c + d * x)) (m * p) * (e * I.tan (c + d * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H1, hl1⟩, H4, H5⟩, ⟨⟨⟨⟨H1, H2⟩, H3⟩, ⟨H1, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H1 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H1 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (e * I.tan (c + d * x)) (m * p) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (I.tan (c + d * x)) p ≠ 0 := (L.pow_ne H2)
  have hx3 : I.tan (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize I.tan (c + d * x) = X1 at *
  generalize I.fn .sec (c + d * x) = X2 at *
  generalize P.pow X1 p = X3 at *
  generalize P.pow (a + b * X2) n = X4 at *
  generalize P.pow (e * X3) m = X5 at *
  generalize P.pow (e * X1) (m * p) = X6 at *
  field_simp
  ring

theorem rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingNondegenerate_holds_real : rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_05_01_04Rule023TanPowerTimesPowerOfLinearInSecRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

def rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingNondegenerate : CalculusRule := { rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewriting with
  id := rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add
      (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1))))) (.nint (.var "p"))), .or (.int
      (.app2 .mul (.var "m") (.var "p"))) (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int
      (-1))) (.pow (.int 2) (.int (-1))))) (.gt (.var "e") (.int 0)))] }

theorem rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.conditions rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.body
        rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.result rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingNondegenerate, rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "p" = p, env "m" = m, env "a" = a,
      env "b" = b, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4, H5⟩ := hF
  have hp1 := L.shift (v := I.fn .cot (c + d * x)) (e := p + -1) (r := P.pow (I.fn .cot
      (c + d * x)) p * (I.fn .cot (c + d * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hd1 : P.powDefined (e * P.pow (I.fn .cot (c + d * x)) p) m := (show e * P.pow (I.fn .cot
      (c + d * x)) p = e * P.pow (I.fn .cot (c + d * x)) p by ring) ▸ H3
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (I.fn .cot (c + d * x)) p * h)
  have hl1 : P.powDefined (e * I.fn .cot (c + d * x)) (m * p) := Mo.powDefined_const_mul_of_nested_power H2 hd1 hn1 (fun ⟨u,
      hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + (0) * w + 0, by
      push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (0)) * hw⟩) (Ho1.imp (fun ⟨z,
        hz⟩ => ⟨1 * z + 0, by push_cast; linear_combination 1 * hz⟩) fun h => by
        simpa only [sub_eq_add_neg] using h) (Ho2.imp (fun ⟨z, hz⟩ => ⟨1 * z + 0,
          by push_cast; linear_combination 1 * hz⟩) fun h => by simpa only [sub_eq_add_neg] using h)
  have hp2 := L.shift (v := e * P.pow (I.fn .cot (c + d * x)) p) (e := m + -1) (r := P.pow
      (e * P.pow (I.fn .cot (c + d * x)) p) m * (e * P.pow (I.fn .cot (c + d * x)) p)⁻¹) 1
      (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := e * I.fn .cot (c + d * x)) (e := m * p + -1) (r := P.pow (e * I.fn .cot
      (c + d * x)) (m * p) * (e * I.fn .cot (c + d * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨H1, hl1⟩, H4, H5⟩, ⟨⟨⟨⟨H1, H2⟩, H3⟩, ⟨H1, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.cot L.fn H1 rfl, fun _ => FunctionHasDerivativeAt.cot L.fn H1 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (e * I.fn .cot (c + d * x)) (m * p) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (I.fn .cot (c + d * x)) p ≠ 0 := (L.pow_ne H2)
  have hx3 : I.fn .cot (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize I.fn .cot (c + d * x) = X1 at *
  generalize I.fn .csc (c + d * x) = X2 at *
  generalize P.pow X1 p = X3 at *
  generalize P.pow (a + b * X2) n = X4 at *
  generalize P.pow (e * X3) m = X5 at *
  generalize P.pow (e * X1) (m * p) = X6 at *
  field_simp
  ring

theorem rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingNondegenerate_holds_real : rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_05_01_04Rule024CotPowerTimesPowerOfLinearInCscRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

end

end OSR.Rubi
