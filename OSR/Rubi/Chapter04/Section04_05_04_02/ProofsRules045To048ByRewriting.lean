module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_02.StatedRules045To048
public import OSR.Toolkit.MonomialPower
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate : CalculusRule := { rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewriting with
  id := rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewriting.id ++ "Nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate.heads : List HeadSemantics := rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewriting.heads

theorem rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate.conditions rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate.body
        rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate.result rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate, rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "p" = p, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := p + -1) (r := P.pow (d * I.fn .sec
      (e + f * x)) p * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.fn .sec (e + f * x)) p * h)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.fn .sec (e + f * x)) p ^ (-k1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.fn .sec (e + f * x)) p) ^ (-k1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.fn .sec (e + f * x)) p = P.pow (d * I.fn .sec
        (e + f * x)) p * c by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.fn .sec (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.fn .sec (e + f * x)) p) n * ((P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.fn .sec (e + f * x)) p) n := (show c * P.pow
      (d * I.fn .sec (e + f * x)) p = c * P.pow (d * I.fn .sec (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) :=
      Mo.powDefined_of_nested_power H4 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.fn .sec (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.fn .sec (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.fn .sec (e + f * x)) p = P.pow (d * I.fn .sec
        (e + f * x)) p * c by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.fn .sec (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.fn .sec (e + f * x)) p) n * ((P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.fn .sec (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.fn .sec
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.fn .sec (e + f * x)) (e := n * p) (r := P.pow (d * I.fn .sec
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨⟨H7, H2⟩, H7, hp6.1⟩, H7, H7⟩, ⟨⟨⟨hp2.1, ⟨H7, H4⟩, hp3.1⟩, ⟨H7, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.sec L.fn H7 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.fn .sec (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.fn .sec (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
      linear_combination I.fn .sec (e + f * x) * h)
  have hx5 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  generalize I.tan (e + f * x) = X8 at *
  field_simp
  ring

theorem rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate.heads
    rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate.heads, rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewriting.heads],
        fun E _ => rubi04_05_04_02Rule045PowerOfLinearInSecTimesSecPowerTimesQuadraticInSecRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)
        (ArccoshDerivativeLaws.real_with_heads E)⟩

def rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate : CalculusRule := { rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewriting with
  id := rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewriting.id ++ "Nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate.heads : List HeadSemantics := rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewriting.heads

theorem rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate.conditions rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate.body
        rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate.result rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate, rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "p" = p, env "n" = n, env "A" = A, env "B" = B, env "C" = C at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := p + -1) (r := P.pow (d * I.fn .csc
      (e + f * x)) p * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.fn .csc (e + f * x)) p * h)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.fn .csc (e + f * x)) p ^ (-k1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.fn .csc (e + f * x)) p) ^ (-k1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.fn .csc (e + f * x)) p = P.pow (d * I.fn .csc
        (e + f * x)) p * c by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.fn .csc (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.fn .csc (e + f * x)) p) n * ((P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.fn .csc (e + f * x)) p) n := (show c * P.pow
      (d * I.fn .csc (e + f * x)) p = c * P.pow (d * I.fn .csc (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) :=
      Mo.powDefined_of_nested_power H4 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.fn .csc (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.fn .csc (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.fn .csc (e + f * x)) p = P.pow (d * I.fn .csc
        (e + f * x)) p * c by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.fn .csc (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.fn .csc (e + f * x)) p) n * ((P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.fn .csc (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.fn .csc (e + f * x)) (e := n * p) (r := P.pow (d * I.fn .csc
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨⟨H7, H2⟩, H7, hp6.1⟩, H7, H7⟩, ⟨⟨⟨hp2.1, ⟨H7, H4⟩, hp3.1⟩, ⟨H7, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H7 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.fn .csc (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.fn .csc (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx5 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
      linear_combination I.fn .csc (e + f * x) * h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  generalize I.fn .cot (e + f * x) = X8 at *
  field_simp
  ring

theorem rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate.heads
    rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate.heads, rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewriting.heads],
        fun E _ => rubi04_05_04_02Rule046PowerOfLinearInCscTimesCscPowerTimesQuadraticInCscRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)
        (ArccoshDerivativeLaws.real_with_heads E)⟩

def rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate : CalculusRule := { rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewriting with
  id := rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewriting.id ++ "Nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate.heads : List HeadSemantics := rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewriting.heads

theorem rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate.conditions rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate.body
        rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate.result rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate, rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "p" = p, env "n" = n, env "A" = A, env "C" = C at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d * I.fn .sec (e + f * x)) (e := p + -1) (r := P.pow (d * I.fn .sec
      (e + f * x)) p * (d * I.fn .sec (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.fn .sec (e + f * x)) p * h)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.fn .sec (e + f * x)) p ^ (-k1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.fn .sec (e + f * x)) p) ^ (-k1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.fn .sec (e + f * x)) p = P.pow (d * I.fn .sec
        (e + f * x)) p * c by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.fn .sec (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.fn .sec (e + f * x)) p) n * ((P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.fn .sec (e + f * x)) p) n := (show c * P.pow
      (d * I.fn .sec (e + f * x)) p = c * P.pow (d * I.fn .sec (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) :=
      Mo.powDefined_of_nested_power H4 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.fn .sec (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.fn .sec (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.fn .sec (e + f * x)) p = P.pow (d * I.fn .sec
        (e + f * x)) p * c by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.fn .sec (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.fn .sec (e + f * x)) p) n * ((P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .sec (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.fn .sec (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.fn .sec
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.fn .sec (e + f * x)) (e := n * p) (r := P.pow (d * I.fn .sec
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.fn .sec
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨⟨H6, H2⟩, H6, hp6.1⟩, H6⟩, ⟨⟨⟨hp2.1, ⟨H6, H4⟩, hp3.1⟩, ⟨H6, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.sec L.fn H6 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.fn .sec (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.fn .sec (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.fn .sec (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
      linear_combination I.fn .sec (e + f * x) * h)
  have hx5 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  generalize I.tan (e + f * x) = X8 at *
  field_simp
  ring

theorem rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate.heads
    rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate.heads, rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewriting.heads],
        fun E _ => rubi04_05_04_02Rule047PowerOfLinearInSecTimesSecPowerTimesQuadraticBinomialInSecRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)
        (ArccoshDerivativeLaws.real_with_heads E)⟩

def rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate : CalculusRule := { rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewriting with
  id := rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewriting.id ++ "Nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate.heads : List HeadSemantics := rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewriting.heads

theorem rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate.conditions rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate.body
        rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate.result rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate, rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "p" = p, env "n" = n, env "A" = A, env "C" = C at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := p + -1) (r := P.pow (d * I.fn .csc
      (e + f * x)) p * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.fn .csc (e + f * x)) p * h)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.fn .csc (e + f * x)) p ^ (-k1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.fn .csc (e + f * x)) p) ^ (-k1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.fn .csc (e + f * x)) p = P.pow (d * I.fn .csc
        (e + f * x)) p * c by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.fn .csc (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.fn .csc (e + f * x)) p) n * ((P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.fn .csc (e + f * x)) p) n := (show c * P.pow
      (d * I.fn .csc (e + f * x)) p = c * P.pow (d * I.fn .csc (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) :=
      Mo.powDefined_of_nested_power H4 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.fn .csc (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.fn .csc (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.fn .csc (e + f * x)) p = P.pow (d * I.fn .csc
        (e + f * x)) p * c by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.fn .csc (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.fn .csc (e + f * x)) p) n * ((P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .csc (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.fn .csc (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.fn .csc (e + f * x)) (e := n * p) (r := P.pow (d * I.fn .csc
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.fn .csc
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨⟨H6, H2⟩, H6, hp6.1⟩, H6⟩, ⟨⟨⟨hp2.1, ⟨H6, H4⟩, hp3.1⟩, ⟨H6, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H6 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.fn .csc (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.fn .csc (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.fn .csc (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx5 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H1)
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
      linear_combination I.fn .csc (e + f * x) * h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  generalize I.fn .cot (e + f * x) = X8 at *
  field_simp
  ring

theorem rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate.heads
    rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate.heads, rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewriting.heads],
        fun E _ => rubi04_05_04_02Rule048PowerOfLinearInCscTimesCscPowerTimesQuadraticBinomialInCscRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)
        (ArccoshDerivativeLaws.real_with_heads E)⟩

end

end OSR.Rubi
