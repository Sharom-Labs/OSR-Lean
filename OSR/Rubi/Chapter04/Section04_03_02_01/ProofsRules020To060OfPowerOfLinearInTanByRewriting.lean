module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules020To060
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.MonomialPower
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate : CalculusRule := { rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewriting with
  id := rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewriting.id ++ "Nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewriting.heads

theorem rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate.conditions rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate.body
        rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate.result rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate, rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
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
      env "d" = d, env "p" = p, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d * I.tan (e + f * x)) (e := p + -1) (r := P.pow (d * I.tan
      (e + f * x)) p * (d * I.tan (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.tan (e + f * x)) p * h)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.tan (e + f * x)) p ^ (-k1) = (P.pow (d * I.tan (e + f * x)) p ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.tan (e + f * x)) p) ^ (-k1) = (P.pow (d * I.tan
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.tan (e + f * x)) p = P.pow (d * I.tan (e + f * x)) p * c by
        ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.tan (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.tan (e + f * x)) p) n * ((P.pow (d * I.tan (e + f * x)) p ^ k1)⁻¹ *
      (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.tan (e + f * x)) p) n := (show c * P.pow (d * I.tan
      (e + f * x)) p = c * P.pow (d * I.tan (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.tan (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) := Mo.powDefined_of_nested_power H4 hd1
      (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0, by
      push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
        (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
        ((-k1)) * j + 0, by
        push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
          (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
          hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
          by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
          (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.tan (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.tan
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.tan (e + f * x)) p)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.tan (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.tan
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.tan (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.tan (e + f * x)) p = P.pow (d * I.tan (e + f * x)) p * c by
        ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.tan (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.tan (e + f * x)) p) n * ((P.pow (d * I.tan
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.tan (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.tan (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r := P.pow
      (d * I.tan (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.tan (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.tan (e + f * x)) (e := n * p) (r := P.pow (d * I.tan
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.tan (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H3, H2⟩, H3, hp6.1⟩, ⟨⟨⟨hp2.1, ⟨H3, H4⟩, hp3.1⟩, ⟨H3, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H3 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.tan (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.tan (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.tan (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by linear_combination I.tan (e + f * x) * h)
  have hn4 : I.tan (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by linear_combination d * h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  field_simp
  ring

theorem rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate.heads
    rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate.heads, rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewriting.heads],
        fun E _ => rubi04_03_02_01Rule059PowerOfLinearInTanTimesTanPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)
        (ArccoshDerivativeLaws.real_with_heads E)⟩

def rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate : CalculusRule := { rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewriting with
  id := rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewriting.id ++ "Nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "n")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "p") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "p"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "p"))
      (.gt (.var "c") (.int 0)))] }

noncomputable def rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewriting.heads

theorem rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate.conditions rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate.body
        rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate.result rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate, rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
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
      env "d" = d, env "p" = p, env "n" = n at *
  have hdk : I.ext.fnDefined "k" [n] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [n] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d * I.fn .cot (e + f * x)) (e := p + -1) (r := P.pow (d * I.fn .cot
      (e + f * x)) p * (d * I.fn .cot (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by
      linear_combination P.pow (d * I.fn .cot (e + f * x)) p * h)
  have hp2 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (d * I.fn .cot (e + f * x)) p ^ (-k1) = (P.pow (d * I.fn .cot
      (e + f * x)) p ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H4) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (c * P.pow (d * I.fn .cot (e + f * x)) p) ^ (-k1) = (P.pow (d * I.fn .cot
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹ := by
    rw [show c * P.pow (d * I.fn .cot (e + f * x)) p = P.pow (d * I.fn .cot
        (e + f * x)) p * c by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := c * P.pow (d * I.fn .cot (e + f * x)) p) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (c * P.pow (d * I.fn .cot (e + f * x)) p) n * ((P.pow (d * I.fn .cot
      (e + f * x)) p ^ k1)⁻¹ * (c ^ k1)⁻¹)) 1 (-k1) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (c * P.pow (d * I.fn .cot (e + f * x)) p) n := (show c * P.pow
      (d * I.fn .cot (e + f * x)) p = c * P.pow (d * I.fn .cot (e + f * x)) p by ring) ▸ H5
  have hl1 : P.powDefined (d * I.fn .cot (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) :=
      Mo.powDefined_of_nested_power H4 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * p) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, p = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (d * I.fn .cot (e + f * x)) p ^ (-k1 - 1) = (P.pow (d * I.fn .cot
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .cot (e + f * x)) p)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow_ne H4) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : c ^ (-k1 - 1) = (c ^ k1)⁻¹ * c⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (c * P.pow (d * I.fn .cot (e + f * x)) p) ^ (-k1 - 1) = (P.pow (d * I.fn .cot
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .cot (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹) := by
    rw [show c * P.pow (d * I.fn .cot (e + f * x)) p = P.pow (d * I.fn .cot
        (e + f * x)) p * c by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := c * P.pow (d * I.fn .cot (e + f * x)) p) (e := n + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (c * P.pow (d * I.fn .cot (e + f * x)) p) n * ((P.pow (d * I.fn .cot
      (e + f * x)) p ^ k1)⁻¹ * (P.pow (d * I.fn .cot (e + f * x)) p)⁻¹ * ((c ^ k1)⁻¹ * c⁻¹))) 1
      (-k1 - 1) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := d * I.fn .cot (e + f * x)) (e := p * (n + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (d * I.fn .cot (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * (d * I.fn .cot
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.fn .cot (e + f * x)) (e := n * p) (r := P.pow (d * I.fn .cot
      (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) * P.pow (d * I.fn .cot
      (e + f * x)) p ^ k1) 1 k1 0 hl1 H4
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨⟨H3, H2⟩, H3, hp6.1⟩, ⟨⟨⟨hp2.1, ⟨H3, H4⟩, hp3.1⟩, ⟨H3, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.cot L.fn H3 rfl, fun _ => FunctionHasDerivativeAt.cot L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (d * I.fn .cot (e + f * x)) (p * (n + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (d * I.fn .cot (e + f * x)) p ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (d * I.fn .cot (e + f * x)) p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H4))
  have hx4 : c ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : I.fn .cot (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H4)
      (by linear_combination d * h)
  have hn4 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
      linear_combination I.fn .cot (e + f * x) * h)
  generalize I.fn .cot (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (d * X1) p = X3 at *
  generalize P.pow (c * X3) n = X4 at *
  generalize c ^ k1 = X5 at *
  generalize X3 ^ k1 = X6 at *
  generalize P.pow (d * X1) (p * (n + -1 * (k1 : 𝕜))) = X7 at *
  field_simp
  ring

theorem rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate.heads
    rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate.heads, rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewriting.heads],
        fun E _ => rubi04_03_02_01Rule060PowerOfLinearInCotTimesCotPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)
        (ArccoshDerivativeLaws.real_with_heads E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" (rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι").conditions (rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι").body (rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι").result (rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι").integrals := by
  refine L.reduction_holds (derivative% (rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion.withImaginaryVariable "ι")) rfl (by decide) fun env hc x hF => ?_
  simp only [CalculusRule.withImaginaryVariable, substituteImaginaryVariable, substituteImaginaryVariableInCondition, and_self, rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "ι" = ι at *
  have hq1 := hc
  have hw1 : ι ≠ 0 := fun h => (one_ne_zero : (1 : 𝕜) ≠ 0) (by linear_combination hq1 - ι * h)
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  refine ⟨by tauto, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (a + b * I.tan (e + f * x)) m * d * I.tan (e + f * x))) hq1 ?_
  ring

theorem rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion.heads rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion.heads, Heads.imaginaryUnit], fun E hE =>
    reductionHoldsForAllExponents_imaginary_complex (z := "ι") hE (by simp [rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion.heads]) rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion (by decide) (by decide)
      (rubi04_03_02_01Rule020PowerOfLinearInTanTimesLinearInTanExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E))⟩

end

end OSR.Rubi
