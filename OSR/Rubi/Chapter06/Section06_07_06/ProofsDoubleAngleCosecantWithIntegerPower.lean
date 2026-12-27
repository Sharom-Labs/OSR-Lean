module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter06.Section06_07_06.StatedRules001To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationFunctions

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the algebraic alignment and integer power used in the split, not the selection tests. -/
def rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithIntegerPower : CalculusRule := { rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting with
  id := "integration.rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithIntegerPower"
  conditions := [.int (.var "n")] }

private theorem rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithIntegerPower_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithIntegerPower.conditions rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithIntegerPower.body rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithIntegerPower.result rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithIntegerPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithIntegerPower, rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨⟨h1, h2, -⟩, h3, -⟩ := hF
  have hs := L.fn.csch_ne _ h2
  have hc := L.fn.sech_ne _ h3
  have h4 : I.fn .sinh (2 * a + 2 * b * x) =
      2 * (I.fn .sinh (a + b * x) * I.fn .cosh (a + b * x)) := by
    rw [show 2 * a + 2 * b * x = a + b * x + (a + b * x) by ring, L.sinh_add]
    ring
  have h5 : I.fn .sinh (2 * a + 2 * b * x) ≠ 0 :=
    h4 ▸ mul_ne_zero two_ne_zero (mul_ne_zero hs hc)
  simp only [L.fn.csch_eq, L.fn.sech_eq]
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (inv_ne_zero hs) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (inv_ne_zero hc) rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (inv_ne_zero h5) rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := (k : 𝕜)) k two_ne_zero rfl rfl
  rw [p1.2, p2.2, p3.2, p4.2, h4]
  refine ⟨⟨h1, L.fn.csch_of _ h5, h4 ▸ p3.1⟩, p4.1, ?_⟩
  rw [mul_inv, mul_inv, mul_zpow, mul_zpow, inv_zpow (2 : 𝕜)]
  have h6 : (2 : 𝕜) ^ k ≠ 0 := zpow_ne_zero k two_ne_zero
  field_simp

theorem rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithIntegerPower_holds_real : rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithIntegerPower.HoldsForAllExponents .real := rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithIntegerPower_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithIntegerPower_holds_complex : rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithIntegerPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithIntegerPower_holds_of_laws InverseFunctionLawsNearPoint.complex


/-- On the real line the hyperbolic secant and the scale factor two are positive. -/
def rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithPositiveRealScale : CalculusRule := { rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting with
  id := "integration.rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithPositiveRealScale"
  conditions := [] }

theorem rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithPositiveRealScale_holds_real : rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithPositiveRealScale.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  let I := FieldInterpretation.real
  let P := PowerExtension.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp [rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewritingWithPositiveRealScale, rubi06_07_06Rule016LinearPowerTimesCschPowerTimesSechPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, Function.update] at hF ⊢
  obtain ⟨⟨hW, hdef, hC⟩, hsdef, _⟩ := hF
  let u := env "a" + env "b" * x
  let w := 2 * env "a" + 2 * env "b" * x
  let B := I.fn .csch u
  let S := I.fn .sech u
  let C := I.fn .csch w
  let n := env "n"
  have hcosh : 0 < I.fn .cosh u := Real.cosh_pos u
  have hS : 0 < S := by dsimp only [S]; rw [L.fn.sech_eq]; exact inv_pos.2 hcosh
  have hSdef : P.powDefined S n := Or.inl hS
  have hs : I.fn .sinh w = 2 * I.fn .sinh u * I.fn .cosh u :=
    (L.fn.cosh_two_mul_and_sinh_two_mul w u (by dsimp [w, u]; ring)).2
  have hs0 : I.fn .sinh u ≠ 0 := L.fn.csch_ne _ hdef
  have hw0 : I.fn .sinh w ≠ 0 := hs ▸ mul_ne_zero (mul_ne_zero two_ne_zero hs0) (Real.cosh_pos u).ne'
  have hB : S * B = 2 * C := by
    dsimp only [S, B, C]
    rw [L.fn.sech_eq, L.fn.csch_eq, L.fn.csch_eq, hs]
    change (I.fn .cosh u)⁻¹ * (I.fn .sinh u)⁻¹ = 2 * (2 * I.fn .sinh u * I.fn .cosh u)⁻¹
    field_simp [hs0, hcosh.ne']
  have hC0 : C ≠ 0 := by
    dsimp only [C]; rw [L.fn.csch_eq]; exact inv_ne_zero hw0
  change P.powDefined B n at hC
  have hCdef : P.powDefined C n := by
    rcases hC with hp | ⟨_, z, hz⟩
    · exact Or.inl (pos_of_mul_pos_right (hB ▸ mul_pos hS hp) (by norm_num))
    · exact Or.inr ⟨hC0, z, hz⟩
  have hProd : P.powDefined (S * B) n := by
    rcases hC with hp | ⟨hb0, z, hz⟩
    · exact Or.inl (mul_pos hS hp)
    · exact Or.inr ⟨mul_ne_zero hS.ne' hb0, z, hz⟩
  have hleft := (L.alg.mul_base S B n (Or.inr hS) hProd hC).2
  have hright := L.alg.mul_base 2 C n (Or.inr (show 0 < (2 : ℝ) by norm_num)) (hB ▸ hProd) hCdef
  have hval : P.pow B n * P.pow S n = P.pow 2 n * P.pow C n := by
    rw [mul_comm (P.pow B n), ← hleft, hB, hright.2]
  have hD := L.fn.csch_of w hw0
  refine ⟨⟨hW, hD, hCdef⟩, hright.1, ?_⟩
  linear_combination -(P.pow (env "c" + env "d" * x) (env "m")) * hval

end OSR.Rubi
