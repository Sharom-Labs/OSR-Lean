module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConjugateBinomialPowers
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # A conjugate binomial needs no separate cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def conjugateBinomialSampleWithN2 (s : String) : ℂ :=
  if s = "p" || s = "c" then -1 else if s = "n2" then 2 else 1

/-- Definedness of the source quadratic already enforces the needed power domain. -/
def rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingWithoutConjugateCut : CalculusRule :=
  { rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingWithoutConjugateCut"
    offCutComplex := [] }

noncomputable def rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingWithoutConjugateCut.heads : List HeadSemantics := rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingWithoutConjugateCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingWithoutConjugateCut.heads rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingWithoutConjugateCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingWithoutConjugateCut.heads, rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  have J : PowerIdentities I P := PowerIdentities.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingWithoutConjugateCut] at hc hF ⊢
  slope_values [rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2, env "p"
      = p, env "q" = q, env "u" = u at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  obtain rfl := q1
  obtain ⟨hD, hx, hQ⟩ := hF
  obtain ⟨dx, hD⟩ := hD
  obtain rfl : p = -q := by linear_combination q3
  obtain ⟨c0, k0⟩ := q6
  have hX := (L.alg.mul_int x n 2 dx).2
  rw [show n * ((2 : ℤ) : ℂ) = 2 * n by push_cast; ring] at hX
  have sc : a + c * P.pow x (2 * n) =
      (-1 * e ^ 2 * c⁻¹)⁻¹ * ((d + e * P.pow x n) * (d + -1 * e * P.pow x n)) := by
    rw [hX]
    field_simp
    linear_combination q2
  have hk : (∃ j : ℤ, q = j) ∨ I.lt 0 (-1 * e ^ 2 * c⁻¹) := q5.imp id And.right
  have hK : P.powDefined (-1 * e ^ 2 * c⁻¹) q := by
    rcases hk with ⟨j, rfl⟩ | h
    · exact L.pow.int_defined _ j k0
    · exact J.pos _ _ h
  have hD2 := L.pow_neg_defined hD
  have ha : (∃ j : ℤ, -q = j) ∨ I.lt 0 d :=
    q4.imp (fun ⟨j, hj⟩ => ⟨-j, by rw [hj]; push_cast; rfl⟩) id
  have hKi : (∃ j : ℤ, -q = j) ∨ I.lt 0 (-1 * e ^ 2 * c⁻¹)⁻¹ := by
    rcases hk with ⟨j, hj⟩ | h
    · exact .inl ⟨-j, by rw [hj]; push_cast; rfl⟩
    · exact .inr (J.pos_inv _ h)
  have hz := complex_conjugate_power_defined (E := E) ha hKi
    (show (d + e * P.pow x n) + (d + -1 * e * P.pow x n) = 2 * d by ring) sc hQ
  obtain ⟨-, sg⟩ := L.take_conjugates J (z := e * P.pow x n) ha rfl (by ring) hKi sc hQ hD2 hz
  refine ⟨⟨dx, hz⟩, by grind, ?_⟩
  rw [sg, (J.inv _ _ hK).2, L.pow_neg hD]
  have n1 := L.pow_ne hD
  field_simp

theorem rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingWithoutConjugateCut_instance :
    IntegralCutPointInstance rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingWithoutConjugateCut rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting.offCutComplex[0]! conjugateBinomialSampleWithN2 2 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewritingWithoutConjugateCut, rubi01_02_02_01Rule009FunctionTimesTwoBinomialPowersRewriting]
  all_goals norm_num [conjugateBinomialSampleWithN2, intValue?_eq_some_iff, Complex.inv_re]
  exact ⟨-1, by norm_num⟩

end OSR.Rubi
