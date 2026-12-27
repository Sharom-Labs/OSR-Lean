module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.OppositeArguments
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- For noninteger powers, the two linear factors must have opposing real slopes in the real coordinate. -/
def rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewritingRealSlopeOrIntegerPower : CalculusRule :=
  { rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting with
    id := "integration.rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewritingRealSlopeOrIntegerPower"
    conditions := rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting.conditions ++
      [.or (.int (.var "p")) (.gt (.pow (.var "e") (.int 2)) (.int 0))]
    description := "Factor the quadratic for integer powers or with opposing real slopes" }

/-- Instance: `a = d = e = m = 1`, `c = -2`, `b = -1`, `p = 1/2`, at `x = 1/4`. -/
theorem rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewritingRealSlopeOrIntegerPower_holds_complex :
    rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewritingRealSlopeOrIntegerPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let I := FieldInterpretation.complex
  let P := PowerExtension.complex
  let L := InterpretationLaws.complex
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  simp only [rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewritingRealSlopeOrIntegerPower,
    rubi01_02_01_02Rule025LinearPowerTimesQuadraticPowerRewriting, assignmentWithIntegrals,
    AllIntegrandsDefined, List.cons_append, List.nil_append] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "p" = p at hc hF ⊢
  casesm* _ ∧ _
  have ha : (∃ k : ℤ, p = k) ∨ I.lt 0 a := by assumption
  have hc' : (∃ k : ℤ, p = k) ∨ I.lt c 0 := by assumption
  have hd : (∃ k : ℤ, p = k) ∨ I.lt 0 d := by assumption
  have he : (∃ k : ℤ, p = k) ∨ I.lt 0 (e ^ 2) := by assumption
  have d0 : d ≠ 0 := by assumption
  have e0 : e ≠ 0 := by assumption
  have hq : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = 0 := by assumption
  have fac : a + b * t + c * t ^ 2 = (d + e * t) * (a * d⁻¹ + c * e⁻¹ * t) := by
    field_simp
    linear_combination -t * hq
  have hp : P.powDefined (a + b * t + c * t ^ 2) p := by assumption
  rw [fac] at hp ⊢
  have key : P.powDefined (d + e * t) p ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * t) p ∧
      P.pow ((d + e * t) * (a * d⁻¹ + c * e⁻¹ * t)) p =
        P.pow (d + e * t) p * P.pow (a * d⁻¹ + c * e⁻¹ * t) p := by
    by_cases hi : ∃ k : ℤ, p = k
    · obtain ⟨k, rfl⟩ := hi
      obtain ⟨u0, v0⟩ := mul_ne_zero_iff.1 (L.pow.ne_zero _ _ hp)
      exact ⟨L.pow.int_defined _ k u0, L.pow.int_defined _ k v0, by rw [L.pow.pow_int, mul_zpow, ← L.pow.pow_int, ← L.pow.pow_int]⟩
    · replace ha := (complex_lt_iff _ _).1 (ha.resolve_left hi)
      replace hc' := (complex_lt_iff _ _).1 (hc'.resolve_left hi)
      replace hd := (complex_lt_iff _ _).1 (hd.resolve_left hi)
      replace he := (complex_lt_iff _ _).1 (he.resolve_left hi)
      have ei : e.im = 0 := by
        have hi' := he.2.1
        have hr := he.2.2
        simp [pow_two] at hi' hr
        by_contra hn
        have er : e.re = 0 := (mul_eq_zero.1 (show e.re * e.im = 0 by linarith)).resolve_right hn
        rw [er] at hr
        nlinarith [mul_self_pos.2 hn]
      have ofReal {z : ℂ} (h : z.im = 0) : ∃ v : ℝ, z = v :=
        ⟨z.re, Complex.ext rfl (by simpa using h)⟩
      obtain ⟨a, rfl⟩ := ofReal ha.2.1
      obtain ⟨c, rfl⟩ := ofReal hc'.1
      obtain ⟨d, rfl⟩ := ofReal hd.2.1
      obtain ⟨e, rfl⟩ := ofReal ei
      obtain ⟨hu, hv, eq⟩ := mul_cpow_of_opposite_linear_factors
        (by simpa using ha.2.2) (by simpa using hc'.2.2) (by simpa using hd.2.2)
        (by exact_mod_cast e0) t p (hp.resolve_right fun h => hi h.2)
      exact ⟨.inl hu, .inl hv, eq⟩
  have hm : P.powDefined (d + e * t) m := by assumption
  have p1 := L.alg.add _ _ _ hm key.1
  simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or]

  refine ⟨⟨p1.1, ⟨d0, e0⟩, key.2.1⟩, ?_⟩
  rw [key.2.2, p1.2]
  ring

end OSR.Rubi
