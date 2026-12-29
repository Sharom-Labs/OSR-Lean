module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_03.StatedLocallyConstantFactor
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerNewPowers
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantSquares


@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The two new bases need no complex cuts when their common order is integral. -/
def rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewritingAtIntegralOrder : CalculusRule :=
  { rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting with
    id := "integration.rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewritingAtIntegralOrder"
    conditions := .int (.var "m") :: rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting.conditions
    offCutComplex := [] }

def rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewritingAtIntegralOrder.heads : List HeadSemantics := []

private theorem sine_bases (E : HeadInterpretation ℂ) :
    let r := rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewritingAtIntegralOrder
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions r.body r.result r.integrals := by
  dsimp only
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  let sine : Expr := .app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
  let linear : Expr := .app2 .add (.var "b") (.app2 .mul (.var "a") sine)
  have hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewritingAtIntegralOrder.conditions
      rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting.body rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting.body [(sine, .var "m"), (linear, .var "m")] := by
    refine restrictedIntegrandHasValueAndPowers_of_integer_exponents L fun env hc x hN z hz => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have hF := hN.self_of_nhds
    simp only [rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewritingAtIntegralOrder] at hc
    slope_values [rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting] at hc hF
    obtain ⟨⟨k, hk⟩, -⟩ := hc
    obtain ⟨_, hd, hlin⟩ := hF
    have hs := L.fn.csc_ne _ hd
    have ht := L.pow.ne_zero _ _ hlin
    have he : env "b" + env "a" * I.sin (env "e" + env "f" * x) =
        I.sin (env "e" + env "f" * x) * (env "a" + env "b" * I.fn .csc (env "e" + env "f" * x)) := by
      rw [L.fn.csc_eq]
      field_simp
      ring
    rcases hz with rfl | rfl
    all_goals
      simp only [sine, linear]
      slope_values [rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting]
      refine ⟨?_, ⟨k, (I.toInt?_eq _ _).2 hk⟩⟩
    · exact hs
    · rw [he]; exact mul_ne_zero hs ht
  dsimp only [sine, linear] at hB
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewritingAtIntegralOrder] at hc
  slope_values [rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "p" =
      p at *
  obtain ⟨-, ⟨k0, j, hj⟩, q1, q2⟩ := hc
  obtain ⟨z1, z2⟩ := hz
  obtain ⟨h1, d1, h2⟩ := hF
  generalize I.ext.fn "k" [m] = K at *
  subst hj
  have s0 := L.pow.ne_zero _ _ z1
  have b0 := L.pow.ne_zero _ _ z2
  have a0 := L.pow.ne_zero _ _ h2
  have D := FunctionHasDerivativeAt.csc L.fn d1 rfl
  have eb : b + a * (I.sin (e + f * x)) = (I.sin (e + f * x)) * (a + b * (I.fn .csc (e + f * x))) :=
      by
    rw [L.fn.csc_eq]
    field_simp
    ring
  have l := logarithmic_derivative_mul_sub_eq_zero (m + -1 * (j : ℂ)) s0 a0 eb
    (u' := (I.cos (e + f * x)) * f) (v' := b * (-((I.fn .csc (e + f * x)) * (I.fn .cot (e + f * x)))
      * f)) (z' := a * ((I.cos (e + f * x)) * f)) (by
      rw [L.fn.csc_eq, L.fn.cot_eq]
      field_simp
      ring)
  have k : m + -1 * (j : ℂ) = m + (-j : ℤ) := by push_cast; ring
  have g1 := L.pow.defined_of_eq_add_int (-j) z1 k
  have g2 := L.pow.defined_of_eq_add_int (-j) z2 k
  have g3 := L.pow.defined_of_eq_add_int (-j) h2 k
  have u1 := L.alg.ne_zero _ _ z1
  have u2 := L.alg.ne_zero _ _ z2
  have s1 := zpow_ne_zero j s0
  have a1 := zpow_ne_zero j a0
  refine ⟨by grind, by grind, by linear_combination l, ?_⟩
  rw [L.pow.pow_eq_pow_mul_zpow (-j) s0 k, L.pow.pow_eq_pow_mul_zpow (-j) b0 k, L.pow.pow_eq_pow_mul_zpow (-j) a0 k]
  have e2 : (b + a * (I.sin (e + f * x))) ^ (-j) = (I.sin (e + f * x)) ^ (-j) *
      (a + b * (I.fn .csc (e + f * x))) ^ (-j) := by rw [eb, mul_zpow]
  rw [e2]
  simp only [zpow_neg]
  field_simp
  dsimp [I]
  ring

theorem rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewritingAtIntegralOrder_holds_complex :
    rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewritingAtIntegralOrder.HoldsForAllExponentsWithHeads rubi04_05_01_03Rule006CosPowerTimesPowerOfLinearInCscRewritingAtIntegralOrder.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => sine_bases E⟩

end OSR.Rubi
