module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula

/-!
# Substitutions by inverse functions with the scale inside the power

Rubi 4.17.3.0 7.1.5 #4 takes the constant `c` out of a power in the new integral, `((c d + e sinh(y))/c)^m = (c d + e sinh(y))^m/c^m`, for an integer `m` or `c > 0`.
The variant `ScaleInsidePower` keeps it inside, and then nothing is asked of `m` or of the sign of `c`, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `((c d + e sinh(y))/c)^m` in place of `(c d + e sinh(y))^m/c^m` in the new integral: no condition on `m`, nor on the sign of `c`. -/
def rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower : CalculusRule := { rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution with
  id := rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .cosh (.var "x"))) (.pow (.app2 .mul (.pow (.var "c") (.int (-1))) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "e") (.app1 .sinh (.var "x"))))) (.var "m"))))]
  conditions := [.ne (.var "c") (.int 0)]
  description := "Rubi 4.17.3.0 7.1.5 #4, with the scale c inside the power, for every m and c" }

/-- The heads `rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower.conditions rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower.body rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower.result rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower.integrals rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower, rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitution] at hc ⊢
  read_rule at hc ⊢
  have c0 := hc
  refine ⟨fun v => I.fn .arcsinh (env "c" * v), fun v => (I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c"),
    fun v => (env "c")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have hz : P.powDefined (env "d" + env "e" * t) (env "m") := by tauto
  have e1 : (env "c")⁻¹ * (env "c" * env "d" + env "e" * (env "c" * t)) = env "d" + env "e" * t := by
    field_simp
  simp only [a1, a2, e1]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "d" + env "e" * t) (env "m") = X at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     field_simp)

theorem rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower.heads rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower.heads], fun E _ => rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower.heads rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower.heads], fun E _ => rubi07_01_05Rule004LinearPowerTimesPowerOfLinearInArcsinhSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
