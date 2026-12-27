module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_01.StatedRules001To036
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula

/-!
# Substitutions by inverse functions with the scale inside the power

Rubi 4.17.3.0 5.5.1 #9 and #10 take the constant `c` out of a power in the new integral, for example `(sec(y)/c)^m = sec(y)^m/c^m`, for an integer `m` or `c > 0`.
The variants `ScaleInsidePower` keep it inside, and then nothing is asked of `m` or of the sign of `c`, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `(sec(y)/c)^m` in place of `sec(y)^m/c^m` in the new integral: no condition on `m`, nor on the sign of `c`. -/
def rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower : CalculusRule := { rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution with
  id := rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app2 .mul (.pow (.app2 .mul (.pow (.var "c") (.int (-1))) (.app1 .sec (.var "x"))) (.var "m")) (.app1 .sec (.var "x")))) (.app1 .tan (.var "x"))))]
  conditions := []
  description := "Rubi 4.17.3.0 5.5.1 #9, with the scale c inside the power, for every m and c" }

/-- The heads `rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower.conditions rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower.body rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower.result rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower.integrals rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env _ => ?_
  simp only [rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower, rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitution]
  read_rule
  refine ⟨fun v => I.fn .arccos ((env "c" * v))⁻¹, fun v => 1 * (env "c" * (I.root (1 - ((env "c" * v))⁻¹ ^ 2) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (1 * (env "c")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arccos_reciprocal_near hu c0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sec_tan_arccos_reciprocal L.fn u0 hf
  have e1 : (env "c")⁻¹ * (env "c" * t) = t := inv_mul_cancel_left₀ c0 t
  simp only [a3, a4, e1]
  refine ⟨hd, mul_ne_zero one_ne_zero (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    have t0 : t ≠ 0 := right_ne_zero_of_mul u0
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower.heads rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower.heads], fun E _ => rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower.heads rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower.heads], fun E _ => rubi05_05_01Rule009XPowerTimesPowerOfLinearInArcsecSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

/-- `(csc(y)/c)^m` in place of `csc(y)^m/c^m` in the new integral: no condition on `m`, nor on the sign of `c`. -/
def rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower : CalculusRule := { rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution with
  id := rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app2 .mul (.pow (.app2 .mul (.pow (.var "c") (.int (-1))) (.app1 .csc (.var "x"))) (.var "m")) (.app1 .csc (.var "x")))) (.app1 .cot (.var "x"))))]
  conditions := []
  description := "Rubi 4.17.3.0 5.5.1 #10, with the scale c inside the power, for every m and c" }

/-- The heads `rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower.conditions rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower.body rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower.result rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower.integrals rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env _ => ?_
  simp only [rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower, rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitution]
  read_rule
  refine ⟨fun v => I.fn .arcsin ((env "c" * v))⁻¹, fun v => (-1) * (env "c" * (I.root (1 - ((env "c" * v))⁻¹ ^ 2) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (-1 * (env "c")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arcsin_reciprocal_near hu c0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.csc_cot_arcsin_reciprocal L.fn u0 hf
  have e1 : (env "c")⁻¹ * (env "c" * t) = t := inv_mul_cancel_left₀ c0 t
  simp only [a3, a4, e1]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    have t0 : t ≠ 0 := right_ne_zero_of_mul u0
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower.heads rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower.heads], fun E _ => rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower.heads rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower.heads], fun E _ => rubi05_05_01Rule010XPowerTimesPowerOfLinearInArccscSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
