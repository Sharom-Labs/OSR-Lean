module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.OppositeArguments

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 1.2.1.3 #66 over `ℂ`: `p` is an integer, or `e` is real. -/
def rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate : CalculusRule := {rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting with
  id := rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.id ++ "Nondegenerate"
  conditions := rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.conditions ++ [.or (.int (.var "p")) (.gt (.pow (.var "e") (.int 2))
      (.int 0))]}

theorem rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine InterpretationLaws.complex.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate, rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
      Expr.closed] at hc hF ⊢
  obtain ⟨hq, ha, hd, hc, he⟩ := hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hm, hn⟩, hp⟩ := hF
  have real : ∀ {z : ℂ}, z.im = 0 → ∃ r : ℝ, z = r := fun {z} h => ⟨z.re, Complex.ext rfl
      (by simpa using h)⟩
  have hd0 : d ≠ 0 := fun h => by have := hd.2.2; simp [h] at this
  have hc0 : c ≠ 0 := fun h => by have := hc.2.2; simp [h] at this
  have he0 : e ≠ 0 := fun h => mul_ne_zero hc0 (pow_ne_zero 2 hd0) (by rw [h] at hq; simpa using hq)
  have e1 : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    field_simp
    linear_combination -x * hq
  rw [e1] at hp ⊢
  have key : PowerExtension.complex.powDefined (d + e * x) p ∧
      PowerExtension.complex.powDefined (a * d⁻¹ + c * e⁻¹ * x) p ∧
      PowerExtension.complex.pow ((d + e * x) * (a * d⁻¹ + c * e⁻¹ * x)) p =
        PowerExtension.complex.pow (d + e * x) p * PowerExtension.complex.pow (a * d⁻¹ + c * e⁻¹ * x) p := by
    by_cases hi : ∃ k : ℤ, p = k
    · obtain ⟨k, rfl⟩ := hi
      have h0 := mul_ne_zero_iff.1 (PowerDerivativeLaws.complex.ne_zero _ _ hp)
      refine ⟨PowerDerivativeLaws.complex.int_defined _ k h0.1, PowerDerivativeLaws.complex.int_defined _ k h0.2, ?_⟩
      simp only [PowerDerivativeLaws.complex.pow_int, mul_zpow]
    · have he := he.resolve_left hi
      obtain ⟨a, rfl⟩ := real (by simpa using ha.2.1)
      obtain ⟨c, rfl⟩ := real (by simpa using hc.1)
      obtain ⟨d, rfl⟩ := real (by simpa using hd.2.1)
      have hei : e.im = 0 := by
        have h1 := he.2.1
        have h2 := he.2.2
        simp [pow_two] at h1 h2
        by_contra h
        have : e.re = 0 := by
          have : e.re * e.im = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_right h
        rw [this] at h2
        nlinarith [mul_self_pos.2 h]
      obtain ⟨e, rfl⟩ := real hei
      have ha : 0 < a := by simpa using ha.2.2
      have hc : c < 0 := by simpa using hc.2.2
      have hd : 0 < d := by simpa using hd.2.2
      obtain ⟨h1, h2, h3⟩ := mul_cpow_of_opposite_linear_factors ha hc hd (by exact_mod_cast he0) x p
        (hp.resolve_right fun h => hi h.2)
      exact ⟨.inl h1, .inl h2, h3⟩
  obtain ⟨h1, h2, h3⟩ := key
  have h4 := PowerAlgebraLaws.complex.add _ _ _ hm h1
  refine ⟨⟨⟨h4.1, hn⟩, ⟨hd0, he0⟩, h2⟩, ?_⟩
  rw [h4.2, h3]
  ring

end OSR.Rubi
