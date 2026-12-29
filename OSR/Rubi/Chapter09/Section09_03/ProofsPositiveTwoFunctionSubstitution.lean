module

public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Comparison
import OSR.Toolkit.ReadsDerivative
import OSR.Toolkit.SubstitutionPowers
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.RealPowers
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # The two-function substitution when the written v-powers have positive base -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {E : HeadInterpretation ℝ}
local notation "I" => FieldInterpretation.real.withHeadInterpretation E
local notation "P" => PowerExtension.realWithHeads E

private theorem real_substitution_power_product (L : InterpretationLaws I P) {v p r q m : ℝ}
    (h : (∃ j : ℤ, q = j) ∧ (∃ i : ℤ, m = i) ∨ 0 < v)
    (hp : (P).powDefined v p) (hr : (P).powDefined v r) :
    (P).powDefined v (m*p+r) ∧ (P).pow v (m*p+r) = (P).pow ((P).pow v p) m * (P).pow v r := by
  rcases h with ⟨_, hm⟩ | hv
  · exact L.pow_pow_mul_pow_of_integer_exponent hm hp hr rfl
  · refine ⟨.inl hv, ?_⟩
    simp only [realWithHeads_pow, Real.rpow_add hv, mul_comm m p, Real.rpow_mul hv.le]

private theorem real_substitution_power_image (L : InterpretationLaws I P) {v w p q m r : ℝ}
    (h : (∃ j : ℤ, q = j) ∧ (∃ i : ℤ, m = i) ∨ 0 < v)
    (hv : (P).powDefined v (m*p+r+1)) (hw : (P).powDefined w 1) (hwq : (P).powDefined w q)
    (hp : -p = (m*p+r+1)*q) (hq : q = 1*q) :
    (P).powDefined ((P).pow v (m*p+r+1) * (P).pow w 1) q ∧
      (P).pow ((P).pow v (m*p+r+1) * (P).pow w 1) q = (P).pow v (-p) * (P).pow w q := by
  have fromInt (hq' : ∃ j : ℤ, q = j) := L.pow_mul_pow_pow_of_integer_exponent hq' hv hw hp hq
  rcases h with ⟨hQ, _⟩ | hv'
  · exact fromInt hQ
  by_cases hQ : ∃ j : ℤ, q = j
  · exact fromInt hQ
  have hw' := hwq.resolve_right (fun h => hQ h.2)
  have hV := Real.rpow_pos_of_pos hv' (m*p+r+1)
  refine ⟨.inl (mul_pos hV (by simpa [realWithHeads_pow, Real.rpow_one] using hw')), ?_⟩
  simp only [realWithHeads_pow, Real.rpow_one, Real.mul_rpow hV.le hw'.le, hp, Real.rpow_mul hv'.le]

private theorem real_substitution_outer_power (L : InterpretationLaws I P) {v p U q m : ℝ}
    (h : (∃ j : ℤ, q = j) ∧ (∃ i : ℤ, m = i) ∨ 0 < v)
    (hU : (P).powDefined ((P).pow v p * U) m) :
    (P).powDefined U m ∧ (P).powDefined ((P).pow v p) m ∧
      (P).pow ((P).pow v p * U) m = (P).pow ((P).pow v p) m * (P).pow U m := by
  have fromInt (hm : ∃ j : ℤ, m = j) := L.mul_pow_of_integer_exponent hm hU
  rcases h with ⟨_, hm⟩ | hv
  · exact fromInt hm
  by_cases hm : ∃ j : ℤ, m = j
  · exact fromInt hm
  have V := Real.rpow_pos_of_pos hv p
  have hU' := (mul_pos_iff_of_pos_left V).1 (hU.resolve_right (fun h => hm h.2))
  exact ⟨.inl hU', .inl V, Real.mul_rpow V.le hU'.le⟩

end

def twoFunctionPositiveV : Condition :=
  .pred Heads.differByPositiveReal.sym "x" (.args [(.app2 .add (.fn "v" (.args [.var "x"]))
    (.app2 .mul (.int 0) rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.body)), .int 0]) (.args [])

/-- Use the real positive-base laws only where the source has a value. -/
def rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnPositiveVChart : CalculusRule := { rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution with
  id := "integration.rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnPositiveVChart"
  conditions := [.eq (.app2 .add (.var "p") (.app2 .mul (.var "q")
      (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.var "r")) (.int 1)))) (.int 0),
    .or (.int (.var "q")) twoFunctionPositiveV, .or (.int (.var "m")) twoFunctionPositiveV] }


def rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnPositiveVChart.heads : List HeadSemantics := [Heads.derivative, Heads.differByPositiveReal]

theorem rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnPositiveVChart_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnPositiveVChart.heads rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnPositiveVChart .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnPositiveVChart.heads, Heads.derivative, Heads.differByPositiveReal], fun E hE => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  have rd : DerivativeHeadHasItsMeaning I := derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnPositiveVChart.heads]) hE
  have hAbove := hE Heads.differByPositiveReal (by simp [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnPositiveVChart.heads]) _ rfl
  refine L.substitution_holds_for_two_unknown_functions rd (fun env => env "m" * env "p" + env "r" + 1) (fun env => 1) (fun env => -1 * env "k" * env "q")
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · simp only [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnPositiveVChart, rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution] at hc h ⊢
    have hchart : (∃ j : ℤ, env "q" = j) ∧ (∃ i : ℤ, env "m" = i) ∨ 0 < I.ext.fn "v" [x] := by
      have pos (hcs : ConditionHolds I P env twoFunctionPositiveV) : 0 < I.ext.fn "v" [x] := by
        obtain ⟨-, -, hh⟩ := hcs
        have hd := ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h)
        have dv : DefinedWithPowers I P (Function.update env "x" x) (.fn "v" (.args [.var "x"])) :=
          hd.2.1
        obtain ⟨r, hr, H⟩ := (hAbove _ _).1 hh x ⟨dv, trivial, hd⟩ trivial
        have H' : I.ext.fn "v" [x] = r := by simpa [evalWithPowers, evalArgumentsWithPowers] using H
        rwa [H']
      rcases hc.2.1 with hq | hp
      · rcases hc.2.2.1 with hm | hp
        · left
          exact ⟨by simpa [ConditionHolds, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
              FieldInterpretation.toInt?_eq, TermIsDefined, exprValue, I] using hq,
            by simpa [ConditionHolds, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
              FieldInterpretation.toInt?_eq, TermIsDefined, exprValue, I] using hm⟩
        · exact .inr (pos hp)
      · exact .inr (pos hp)
    change (∃ j : ℤ, env "q" = j) ∧ (∃ i : ℤ, env "m" = i) ∨ 0 < (FieldInterpretation.real.withHeadInterpretation E).ext.fn "v" [x] at hchart
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h hchart ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "q" = q, env "m" = m, env "r" = r at *
    have hpq := hc.1
    have hvp : P.powDefined v p := h.1.2.1.1.2
    have hwq : P.powDefined w q := h.1.2.1.2.2
    have hM := h.1.2.2
    have hvr : P.powDefined v r := h.2.2
    have hp : -p = (m*p+r+1)*q := by linear_combination -hpq
    have hq : q = 1*q := by ring
    have hA := real_substitution_power_product L hchart hvp hvr
    have pv := L.pow_succ_exponent hA.1
    have pw : P.powDefined w 1 ∧ P.pow w 1 = w := L.pow_one_exponent (L.pow.ne_zero _ _ hwq)
    obtain ⟨d, e⟩ := real_substitution_power_image L hchart pv.1 pw.1 hwq hp hq
    have v0 := L.alg.ne_zero _ _ hvp
    have e2 : a * P.pow v p + b * P.pow w q =
        P.pow v p * (a + b * P.pow (P.pow v (m * p + r + 1) * P.pow w (1)) (q)) := by
      rw [e, L.pow_neg hvp]
      dsimp only [P]
      field_simp
      <;> ring
    rw [e2] at hM ⊢
    obtain ⟨f1, f2, f3⟩ := real_substitution_outer_power L hchart hM
    rw [f3]
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hvp)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hwq)
    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pw.2, and_true]; tauto, ⟨d, f1⟩, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2, hA.2]
    generalize P.pow (P.pow v p) m = Z
    linear_combination k * M * Z * P.pow v r * (-w * v' * hp - v * w' * hq + q * ((m * p + r + 1) * w * v' * i1 + (1) * v * w' * i2))
  · read_powers at h ⊢
    refine (L.eventually_powDefined (f := id) continuousAt_id h.1).and ?_
    exact L.eventually_powDefined (f := fun y => env "a" + env "b" * P.pow y (env "q"))
      (continuousAt_const.add (continuousAt_const.mul (L.pow_continuousAt (f := id) continuousAt_id h.1))) h.2
  · simp only [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnPositiveVChart, rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution] at hc ⊢
    read_powers at hc ⊢


end OSR.Rubi
