module

public import OSR.FractionalPower.PrincipalValues.Statement

public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.GroupedTrinomialPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_01_03.Lemmas
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.OppositeArguments

@[expose] public section
noncomputable section

/-! # Splitting a quadratic at an affine factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Split the quadratic under the real power-domain conditions. -/
def rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainReal : CalculusRule := { rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainReal"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:66"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .or (.int (.var "p")) (.or (.nint (.var "m")) (.ge (.int 0) (.var "c"))),
    .or (.int (.var "p")) (.or (.nint (.var "m")) (.ge (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))))) (.var "d")) (.int 0)))] }

theorem rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainReal_holds_real : rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainReal.HoldsForAllExponents .real := by
  let K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainReal.conditions rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainReal.body
    rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainReal.result rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainReal.integrals
  intro env hcs t hF
  simp [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainReal, rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hrel, hd0, he0, hc, hs⟩ := hcs
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  have factor (z : ℝ) : (d + e * z) * (a * d⁻¹ + c * e⁻¹ * z) = a + b * z + c * z ^ 2 := by
    field_simp
    linear_combination z * hrel
  have step (z : ℝ) (h₁ : PowerExtension.real.powDefined (d + e * z) m)
      (h₂ : PowerExtension.real.powDefined (a + b * z + c * z ^ 2) p) :
      PowerExtension.real.powDefined (d + e * z) (m + p) ∧
      PowerExtension.real.powDefined (a * d⁻¹ + c * e⁻¹ * z) p ∧
      PowerExtension.real.pow (d + e * z) (m + p) * PowerExtension.real.pow (a * d⁻¹ + c * e⁻¹ * z) p =
        PowerExtension.real.pow (d + e * z) m * PowerExtension.real.pow (a + b * z + c * z ^ 2) p := by
    rw [← factor] at h₂ ⊢
    generalize hU : d + e * z = U, hV : a * d⁻¹ + c * e⁻¹ * z = V at h₁ h₂ ⊢
    have hUV : U * V ≠ 0 := K.ne_zero _ _ h₂
    have hpow : PowerExtension.real.powDefined U p ∧ PowerExtension.real.powDefined V p ∧
        PowerExtension.real.pow (U * V) p = PowerExtension.real.pow U p * PowerExtension.real.pow V p := by
      by_cases hi : ∃ j, FieldInterpretation.real.toInt? p = some j
      · obtain ⟨j, rfl⟩ := exists_eq_intCast_of_toInt? hi
        exact ⟨K.int_defined _ j (left_ne_zero_of_mul hUV), K.int_defined _ j (right_ne_zero_of_mul hUV),
          by simp [PowerExtension.real, Real.rpow_intCast, mul_zpow]⟩
      · have hip : ¬ ∃ j : ℤ, p = j := fun ⟨j, hj⟩ =>
          hi ⟨j, (FieldInterpretation.real.toInt?_eq _ _).2 hj⟩
        have hpos : 0 < U * V := h₂.resolve_right fun h => hip h.2
        have hUpos : 0 < U := by
          by_cases hm : ∀ j, ¬FieldInterpretation.real.toInt? m = some j
          · exact h₁.resolve_right fun ⟨_, j, hj⟩ => hm j ((FieldInterpretation.real.toInt?_eq _ _).2 hj)
          · have hc0 : c ≤ 0 := ((hc.resolve_left hi).resolve_left hm).elim
              (fun h : c < 0 => h.le) (fun h => le_of_eq h.symm)
            have hs0 : 0 ≤ (a * e ^ 2 + -(c * d ^ 2)) * d := by
              rcases (hs.resolve_left hi).resolve_left hm with h | h | h
              · exact le_of_lt (show 0 < (a * e ^ 2 + -(c * d ^ 2)) * d from h)
              · rw [h, zero_mul]
              · exact (hd0 h).elim
            have hs' : 0 ≤ (a * d⁻¹ - c / e ^ 2 * d) := by
              rw [show a * d⁻¹ - c / e ^ 2 * d = ((a * e ^ 2 + -(c * d ^ 2)) * d) / (e ^ 2 * d ^ 2) by
                field_simp; ring]
              exact div_nonneg hs0 (by positivity)
            by_contra! hUneg
            have hv : V = (a * d⁻¹ - c / e ^ 2 * d) + c / e ^ 2 * U := by
              rw [← hV, ← hU]
              field_simp
              ring
            have hV0 : 0 ≤ V := by
              rw [hv]
              exact add_nonneg hs' (mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hc0 (by positivity)) hUneg)
            exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hUneg hV0)) hpos
        have hVpos := pos_of_mul_pos_right hpos hUpos.le
        exact ⟨Or.inl hUpos, Or.inl hVpos, Real.mul_rpow hUpos.le hVpos.le⟩
    obtain ⟨hUp, hVp, hprod⟩ := hpow
    obtain ⟨hs, hsum⟩ := Section01_02_01_03.real_pow_add U m p h₁ hUp
    exact ⟨hs, hVp, by rw [hprod, hsum, mul_assoc]⟩
  refine ⟨⟨⟨?_, hM⟩, ⟨⟨Or.inl hd0, Or.inl he0⟩, ?_⟩⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hQ] with z h₁ h₂
    exact (step z h₁ h₂).1
  · filter_upwards [hL, hQ] with z h₁ h₂
    exact (step z h₁ h₂).2.1
  have heq := (step t hL.self_of_nhds hQ.self_of_nhds).2.2
  convert h using 1
  linear_combination -PowerExtension.real.pow (f + g * t) n * heq

/-- Split the quadratic under the complex power-domain conditions. -/
def rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainComplex : CalculusRule := { rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainComplex"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:66"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int (2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int (2))))) (.int (0)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "d") (.int 0)),
    .or (.int (.var "p")) (.gt (.int 0) (.var "c")),
    .or (.int (.var "p")) (.gt (.pow (.var "e") (.int 2)) (.int 0))] }

theorem rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainComplex_holds_complex : rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainComplex.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine InterpretationLaws.complex.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainComplex, rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
      Expr.closed] at hc hF ⊢
  obtain ⟨hq, hd0, he0, ha, hd, hc, he⟩ := hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨hm, hn⟩, hp⟩ := hF
  have real : ∀ {z : ℂ}, z.im = 0 → ∃ r : ℝ, z = r := fun {z} h => ⟨z.re, Complex.ext rfl
      (by simpa using h)⟩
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
      have ha := ha.resolve_left hi
      have hd := hd.resolve_left hi
      have hc := hc.resolve_left hi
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



/-- Factor the quadratic without splitting its principal power. -/
def rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithGroupedQuadraticPower : CalculusRule := { rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithGroupedQuadraticPower"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m:66"
  integrals := [("I1", groupedTrinomialResidual
    (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))
      (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.var "x"))]
  conditions := affineRootConditions }

def rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithGroupedQuadraticPower.heads : List HeadSemantics := []

theorem rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithGroupedQuadraticPower_holds_complex :
    rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithGroupedQuadraticPower.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithGroupedQuadraticPower.heads .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads (by decide)
  refine ⟨by simp [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithGroupedQuadraticPower.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  simpa only [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithGroupedQuadraticPower, rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting, CalculusRule.HoldsOffBranchCutsWithPowers,
    CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, groupedTrinomialSource] using
    grouped_trinomial_reduction E affineRootConditions _ (.var "x") (.pow (.var "x") (.int 2)) (fun _ hc => hc)
      (fun _ _ x => by simpa [evalWithPowers] using (PowerDerivativeLaws.complexWithHeads E).pow_two x)


def groupedQuadraticReleaseFactorSplitExample : String → ℂ
  | "b" => 1
  | "c" => 1
  | "e" => Complex.I
  | "p" => 1 / 2
  | "f" => 1
  | "g" => 1
  | "m" => 1
  | "n" => 1
  | _ => 0

/-- On the regular source at `x = 1`, the nonreal slope is allowed even when `d = 0`. -/
theorem rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithGroupedQuadraticPower_instance_complex :
    let E : HeadInterpretation ℂ := HeadInterpretation.none
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithGroupedQuadraticPower.conditions, ConditionHoldsWithPowers I P groupedQuadraticReleaseFactorSplitExample c) ∧
      DefinedWithPowers I P (Function.update groupedQuadraticReleaseFactorSplitExample "x" 1) rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithGroupedQuadraticPower.body := by
  norm_num [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithGroupedQuadraticPower, rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,
    affineRootConditions, ConditionHoldsWithPowers, groupedQuadraticReleaseFactorSplitExample, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Function.update, Expr.closed,
    Complex.cpow_two, Complex.I_sq]

end OSR.Rubi
