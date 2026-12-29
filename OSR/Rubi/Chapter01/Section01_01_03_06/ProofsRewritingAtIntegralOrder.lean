module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedLocallyConstantFactor
import OSR.Toolkit.PowerIdentities

import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerNewPowers

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The new power needs no complex branch restriction at integral order. -/
def rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewritingAtIntegralProductOrder : CalculusRule :=
  { rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewritingAtIntegralProductOrder"
    conditions := .int (.app2 .mul (.var "n") (.var "p")) :: rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting.conditions
    offCutComplex := [] }

def rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewritingAtIntegralProductOrder.heads : List HeadSemantics := []

private theorem without_cut (E : HeadInterpretation ℂ) :
    let r := rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewritingAtIntegralProductOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewritingAtIntegralProductOrder.conditions
      rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting.body rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting.body [((.var "x"), (.app2 .mul (.var "n") (.var "p")))] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc x hN z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hF := hN.self_of_nhds
    simp only [rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewritingAtIntegralProductOrder] at hc
    slope_values [rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting] at hc hF ⊢
    obtain ⟨⟨k, hk⟩, hcs⟩ := hc
    refine ⟨?_, ⟨k, (I.toInt?_eq _ _).2 hk⟩⟩
    exact L.pow.ne_zero _ _ hF.1.1.2.1
  let J := PowerIdentities.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewritingAtIntegralProductOrder] at hc
  slope_values [rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨-, q1, q2, q3, q4⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  have hm : P.powDefined (g * x) m := by grind
  have hi : P.powDefined x n := by grind
  have hb : P.powDefined (b * P.pow x n) p := by grind
  have x0 := L.pow.ne_zero _ _ hz
  have hx : P.powDefined x m := by
    rcases q2 with ⟨l, rfl⟩ | h
    · exact L.pow.int_defined _ _ x0
    · have := J.mul_pos _ _ _ (J.pos_inv _ h) hm
      rwa [inv_mul_cancel_left₀ q3] at this
  obtain ⟨m0, g0⟩ := L.take_constant q2 rfl hm hx
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hb hb (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.mul_int x n (-j) hi
  obtain ⟨m4, g4⟩ := L.alg.add _ _ _ hz m2
  rw [show n * p + n * ((-j : ℤ) : ℂ) = n * (p + -1 * j) by push_cast; ring] at m4 g4
  obtain ⟨m5, g5⟩ := L.alg.add _ _ _ hx hz
  have m6 := L.pow.int_defined b j q4
  refine ⟨by grind, by grind, by ring, ?_⟩
  have n1 := L.pow_ne hz
  have n2 := zpow_ne_zero j q4
  have n3 := zpow_ne_zero j (L.pow_ne hi)
  rw [g0, g1, g4, g5, g2, L.pow.pow_int]
  simp only [zpow_neg, zpow_zero, zpow_one, mul_one, mul_zpow]
  generalize P.pow x (n * p) = y1 at *
  generalize b ^ j = y2 at *
  generalize P.pow x n ^ j = y3 at *
  field_simp
  change _ * P.pow (b * P.pow x n) p * _ * _ * _ = _
  dsimp [P]
  ring

theorem rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewritingAtIntegralProductOrder_holds_complex :
    rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewritingAtIntegralProductOrder.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewritingAtIntegralProductOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => without_cut E⟩

end OSR.Rubi
