module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Comparison
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # The two-function substitution on positive and signed power charts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
variable {E : HeadInterpretation ℝ}
local notation "I" => FieldInterpretation.real.withHeadInterpretation E
local notation "P" => PowerExtension.realWithHeads E

private theorem even_order_of_half_int {p : ℝ} (h : ∃ i : ℤ, p * 2⁻¹ = i) :
    ∃ i : ℤ, p = i ∧ Even i := by
  obtain ⟨i, hi⟩ := h
  refine ⟨2 * i, ?_, even_two_mul i⟩
  push_cast
  linarith

private theorem positive_rpow_of_even_order {v p : ℝ} (hv : v ≠ 0)
    (h : ∃ i : ℤ, p * 2⁻¹ = i) : 0 < v ^ p := by
  rw [RealRule.rpow_even h]
  exact Real.rpow_pos_of_pos (abs_pos.2 hv) p

private theorem real_substitution_power_product (L : InterpretationLaws I P) {v p r m : ℝ}
    (h : (∃ i : ℤ, m = i) ∨ (0 < v ∨ (∃ i : ℤ, p * 2⁻¹ = i) ∧ (∃ i : ℤ, m*p * 2⁻¹ = i)))
    (hp : (P).powDefined v p) (hr : (P).powDefined v r) :
    (P).powDefined v (m*p+r) ∧ (P).pow v (m*p+r) = (P).pow ((P).pow v p) m * (P).pow v r := by
  rcases h with hm | hv | ⟨hP, hMP⟩
  · exact L.pow_pow_mul_pow_of_integer_exponent hm hp hr rfl
  · refine ⟨.inl hv, ?_⟩
    simp only [realWithHeads_pow, Real.rpow_add hv, mul_comm m p, Real.rpow_mul hv.le]
  · have H := RealPowerIsDefined.rpow_rpow_of_rpow_pos hp
        (positive_rpow_of_even_order (L.pow.ne_zero _ _ hp) hP) (q := m)
        (fun _ _ _ => even_order_of_half_int (by simpa only [mul_comm p m] using hMP))
    rw [mul_comm p m] at H
    have A := L.alg.add _ _ _ H.1 hr
    exact ⟨A.1, A.2.trans (by simpa only [realWithHeads_pow] using congrArg (· * v ^ r) H.2.symm)⟩

private theorem real_substitution_power_image (L : InterpretationLaws I P) {v w p q S : ℝ}
    (h : (∃ j : ℤ, q = j) ∨ (0 < v ∨ (∃ i : ℤ, p * 2⁻¹ = i) ∧ (∃ i : ℤ, S * 2⁻¹ = i)))
    (hv : (P).powDefined v S) (hw : (P).powDefined w 1) (hwq : (P).powDefined w q)
    (hp : -p = S*q) (hq : q = 1*q) :
    (P).powDefined ((P).pow v S * (P).pow w 1) q ∧
      (P).pow ((P).pow v S * (P).pow w 1) q = (P).pow v (-p) * (P).pow w q := by
  by_cases hQ : ∃ j : ℤ, q = j
  · exact L.pow_mul_pow_pow_of_integer_exponent hQ hv hw hp hq
  have hw' := hwq.resolve_right (fun h => hQ h.2)
  have H : 0 < v ^ S ∧ (v ^ S) ^ q = v ^ (-p) := by
    rcases h.resolve_left hQ with hV | ⟨hP, hS⟩
    · exact ⟨Real.rpow_pos_of_pos hV S, by rw [← Real.rpow_mul hV.le, hp]⟩
    · have hV := positive_rpow_of_even_order (L.pow.ne_zero _ _ hv) hS
      have he : ∃ i : ℤ, (-p) * 2⁻¹ = i := by
        obtain ⟨i, hi⟩ := hP
        exact ⟨-i, by rw [neg_mul, hi, Int.cast_neg]⟩
      exact ⟨hV, by rw [hp]; exact (RealPowerIsDefined.rpow_rpow_of_rpow_pos hv hV
        (fun _ _ _ => even_order_of_half_int (hp ▸ he))).2⟩
  refine ⟨.inl (mul_pos H.1 (by simpa [realWithHeads_pow, Real.rpow_one] using hw')), ?_⟩
  simp only [realWithHeads_pow, Real.rpow_one, Real.mul_rpow H.1.le hw'.le, H.2]

private theorem real_substitution_outer_power (L : InterpretationLaws I P) {v p U m : ℝ}
    (h : (∃ i : ℤ, m = i) ∨ (0 < v ∨ (∃ i : ℤ, p * 2⁻¹ = i))) (hp : (P).powDefined v p)
    (hU : (P).powDefined ((P).pow v p * U) m) :
    (P).powDefined U m ∧ (P).powDefined ((P).pow v p) m ∧
      (P).pow ((P).pow v p * U) m = (P).pow ((P).pow v p) m * (P).pow U m := by
  by_cases hm : ∃ j : ℤ, m = j
  · exact L.mul_pow_of_integer_exponent hm hU
  have V := (h.resolve_left hm).elim (fun hv => Real.rpow_pos_of_pos hv p)
    (positive_rpow_of_even_order (L.pow.ne_zero _ _ hp))
  have hU' := (mul_pos_iff_of_pos_left V).1 (hU.resolve_right (fun h => hm h.2))
  exact ⟨.inl hU', .inl V, Real.mul_rpow V.le hU'.le⟩

end

def twoFunctionPositiveV : Condition :=
  .pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .add (.fn "v" (.args [.var "x"]))
    (.app2 .mul (.int 0) rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution.body)), .int 0]) (.args [])

def twoFunctionOrderS : Expr :=
  .app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.var "r")) (.int 1)

def twoFunctionEvenOrder (e : Expr) : Condition :=
  .int (.app2 .mul e (.pow (.int 2) (.int (-1))))

/-- Use integral powers, positive bases, or the appropriate signed even orders. -/
def rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnSignedVChart : CalculusRule := { rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution with
  id := "integration.rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnSignedVChart"
  legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:30"
  conditions := [.eq (.app2 .add (.var "p") (.app2 .mul (.var "q")
      (.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.var "r")) (.int 1)))) (.int 0),
    .or (.int (.var "q")) (.or twoFunctionPositiveV (twoFunctionEvenOrder (.var "p"))),
    .or (.int (.var "q")) (.or twoFunctionPositiveV (twoFunctionEvenOrder twoFunctionOrderS)),
    .or (.int (.var "m")) (.or twoFunctionPositiveV (twoFunctionEvenOrder (.var "p"))),
    .or (.int (.var "m")) (.or twoFunctionPositiveV (twoFunctionEvenOrder (.app2 .mul (.var "m") (.var "p"))))] }


def rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnSignedVChart.heads : List HeadSemantics := [Heads.derivative, Heads.differByPositiveReal]


theorem rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnSignedVChart_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnSignedVChart.heads rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnSignedVChart .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnSignedVChart.heads, Heads.derivative, Heads.differByPositiveReal], fun E hE => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  have rd : DerivativeHeadHasItsMeaning I := derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnSignedVChart.heads]) hE
  have hAbove := hE Heads.differByPositiveReal (by simp [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnSignedVChart.heads]) _ rfl
  refine L.substitution_holds_for_two_unknown_functions rd (fun env => env "m" * env "p" + env "r" + 1) (fun env => 1) (fun env => -1 * env "k" * env "q")
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · simp only [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnSignedVChart, rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution] at hc h ⊢
    have pos (hcs : ConditionHolds I P env twoFunctionPositiveV) : 0 < I.ext.fn "v" [x] := by
      obtain ⟨-, -, hh⟩ := hcs
      have hd := ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h)
      have dv : DefinedWithPowers I P (Function.update env "x" x) (.fn "v" (.args [.var "x"])) :=
        hd.2.1
      obtain ⟨r, hr, H⟩ := (hAbove _ _).1 hh x ⟨dv, trivial, hd⟩ trivial
      have H' : I.ext.fn "v" [x] = r := by simpa [evalWithPowers, evalArgumentsWithPowers] using H
      rwa [H']
    have hqP := hc.2.1
    have hqS := hc.2.2.1
    have hmP := hc.2.2.2.1
    have hmMP := hc.2.2.2.2.1
    have pack {e f : Expr} {j : String}
        (h₁ : ConditionHolds I P env (.or (.int (.var j)) (.or twoFunctionPositiveV (twoFunctionEvenOrder e))))
        (h₂ : ConditionHolds I P env (.or (.int (.var j)) (.or twoFunctionPositiveV (twoFunctionEvenOrder f)))) :
        ConditionHolds I P env (.int (.var j)) ∨ 0 < I.ext.fn "v" [x] ∨
          ConditionHolds I P env (twoFunctionEvenOrder e) ∧ ConditionHolds I P env (twoFunctionEvenOrder f) := by
      rcases h₁ with h₁ | h₁ | h₁
      · exact .inl h₁
      · exact .inr (.inl (pos h₁))
      rcases h₂ with h₂ | h₂ | h₂
      · exact .inl h₂
      · exact .inr (.inl (pos h₂))
      · exact .inr (.inr ⟨h₁, h₂⟩)
    have hQ := pack hqP hqS
    have hMchart := pack hmP hmMP
    clear pack hqP hqS hmP hmMP pos
    simp only [twoFunctionEvenOrder, twoFunctionOrderS, I, P] at hQ hMchart
    read_powers at hQ hMchart
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h hQ hMchart ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "q" = q, env "m" = m, env "r" = r at *
    have hpq := hc.1
    have hvp : P.powDefined v p := h.1.2.1.1.2
    have hwq : P.powDefined w q := h.1.2.1.2.2
    have hM := h.1.2.2
    have hvr : P.powDefined v r := h.2.2
    have hp : -p = (m*p+r+1)*q := by linear_combination -hpq
    have hq : q = 1*q := by ring
    have hA := real_substitution_power_product L hMchart hvp hvr
    have pv := L.pow_succ_exponent hA.1
    have pw : P.powDefined w 1 ∧ P.pow w 1 = w := L.pow_one_exponent (L.pow.ne_zero _ _ hwq)
    obtain ⟨d, e⟩ := real_substitution_power_image L hQ pv.1 pw.1 hwq hp hq
    have v0 := L.alg.ne_zero _ _ hvp
    have e2 : a * P.pow v p + b * P.pow w q =
        P.pow v p * (a + b * P.pow (P.pow v (m * p + r + 1) * P.pow w (1)) (q)) := by
      rw [e, L.pow_neg hvp]
      dsimp only [P]
      field_simp
      <;> ring
    rw [e2] at hM ⊢
    obtain ⟨f1, f2, f3⟩ := real_substitution_outer_power L (hMchart.imp id (Or.imp id And.left)) hvp hM
    rw [f3]
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hvp)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hwq)
    clear hc hQ hMchart

    refine ⟨by tauto, pv.1, pw.1, by simp only [pv.1, pw.1, pw.2, and_true]; tauto, ⟨d, f1⟩, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2, hA.2]
    generalize P.pow (P.pow v p) m = Z
    linear_combination k * M * Z * P.pow v r * (-w * v' * hp - v * w' * hq + q * ((m * p + r + 1) * w * v' * i1 + (1) * v * w' * i2))
  · read_powers at h ⊢
    refine (L.eventually_powDefined (f := id) continuousAt_id h.1).and ?_
    exact L.eventually_powDefined (f := fun y => env "a" + env "b" * P.pow y (env "q"))
      (continuousAt_const.add (continuousAt_const.mul (L.pow_continuousAt (f := id) continuousAt_id h.1))) h.2
  · simp only [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnSignedVChart, rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution] at hc ⊢
    read_powers at hc ⊢


end OSR.Rubi
