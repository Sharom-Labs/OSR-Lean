module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Exact value and domain tests for the two-function real substitution -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section
set_option quotPrecheck false
local notation "srcRule" => rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution
local notation "F" => (srcRule).body
local notation "V" => Expr.fn "v" (.args [.var "x"])
local notation "W" => Expr.fn "w" (.args [.var "x"])
local notation "S" => Expr.app2 .add (.app2 .add (.app2 .mul (.var "m") (.var "p")) (.var "r")) (.int 1)
local notation "Y" => Expr.app2 .mul (.pow V S) W
local notation "B" => Expr.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow Y (.var "q")))
local notation "D" e:arg => Expr.bind ⟨"calculus1", "diff"⟩ "x" (.args [e]) (.args [.var "x"])
local notation "J" => Expr.app2 .mul Y (.app2 .add
  (.app2 .mul (.app2 .mul S (D V)) (.pow V (.int (-1)))) (.app2 .mul (D W) (.pow W (.int (-1)))))
local notation "R" => Expr.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "k")) (.var "q"))
  (.app2 .mul (.pow B (.var "m")) J)

/-- Require precisely the written real image powers and the scalar Jacobian equation. -/
def rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnItsDomain : CalculusRule := { srcRule with
  id := "integration.rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnItsDomain"
  legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:30"
  conditions := [.pred ⟨"osr1", "rewrites"⟩ "x" (.args [F, R]) (.args [])] }

local notation "r" => rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnItsDomain

def rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnItsDomain.heads : List HeadSemantics :=
  [Heads.derivative, Heads.rewrites]

/-- Here the coefficient is `-k*q` and the explicit Jacobian is
`y*(S*v'/v+w'/w)`. The remainder must have its value even when the coefficient vanishes. -/
theorem rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnItsDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnItsDomain.heads r .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnItsDomain.heads,
    Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  have rd : DerivativeHeadHasItsMeaning I := derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnItsDomain.heads]) hE
  have rew := hE Heads.rewrites (by simp [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnItsDomain.heads]) _ rfl
  refine L.substitution_holds_near_point fun env hc t ht => ?_
  change (∀ᶠ z in 𝓝 t, TermIsDefined I P (Function.update env "x" z) F) at ht
  let s := env "m" * env "p" + env "r" + 1
  let v : ℝ → ℝ := fun x => I.ext.fn "v" [x]
  let w : ℝ → ℝ := fun x => I.ext.fn "w" [x]
  let y : ℝ → ℝ := fun x => P.pow (v x) s * w x
  let dv := I.ext.bind ⟨"calculus1", "diff"⟩ [v] [t]
  let dw := I.ext.bind ⟨"calculus1", "diff"⟩ [w] [t]
  let y' := y t * (s * dv * (v t)⁻¹ + dw * (w t)⁻¹)
  let c := -1 * env "k" * env "q"
  obtain ⟨⟨-, -, hrew⟩, -⟩ := hc
  have hF := ht.mono fun z hz => (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).2.mpr hz
  have hR := (rew _ _).mp hrew t hF
  have near := (ht.and hR).mono fun x ⟨hx, hr, he⟩ => by
    have hr := (L.evalWithPowers_eq_exprValue_and_defined_iff _ R).2.mp hr
    have he := ((L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1.symm.trans he).trans
      (L.evalWithPowers_eq_exprValue_and_defined_iff _ R).1
    simp only [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution] at hx
    read_powers at hr hx
    exact And.intro hx (And.intro hr he)
  have hv := (rd.near (near.mono fun _ h => ⟨h.1.2.1, h.1.1.1.1.2.2⟩)).self_of_nhds
  have hw := (rd.near (near.mono fun _ h => ⟨h.1.1.2.1.2.1, h.1.1.1.2.2.2⟩)).self_of_nhds
  obtain ⟨_, hD, hEq⟩ := near.self_of_nhds
  have hS := hD.1.1.1.1.2
  have hy := (L.hasDerivAt_pow_comp hv (.inr hS)).fun_mul hw
  rw [L.pow_pred_exponent hS] at hy
  refine ⟨y, y', c, hy.congr_deriv ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [y', y, dv, dw, v, w]
    have w0 := L.pow.ne_zero _ _ (near.self_of_nhds.1.1.2.1.2.2)
    field_simp; ring
  · refine near.mono fun x h => ?_
    read_powers
    exact h.2.1.1.1.1
  · intro x
    read_powers
    rfl
  · read_powers
    have hq := hD.1.1.2
    have hm := hD.1.2
    exact (L.eventually_powDefined (f := id) continuousAt_id hq).and
      (L.eventually_powDefined (f := fun z => env "a" + env "b" * P.pow z (env "q"))
        (continuousAt_const.add (continuousAt_const.mul (L.pow_continuousAt (f := id) continuousAt_id hq))) hm)
  · simp only [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnItsDomain]
    change exprValue I P (Function.update env "x" t) F = _
    rw [hEq]
    read_powers
    rfl
  · exact .of_forall fun x Φ => by
      simp only [rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitutionOnItsDomain,
        rubi09_03Rule034SumOfFunctionAndDerivativeTimesPowerOfPowerSumInFunctionTimesFunctionPowerSubstitution]
      read_powers
      rfl

end
end OSR.Rubi
