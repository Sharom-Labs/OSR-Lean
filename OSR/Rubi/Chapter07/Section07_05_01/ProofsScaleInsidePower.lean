module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules001To036
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseHyperbolicSecant
import OSR.Toolkit.ReductionScale

/-!
# Substitutions by inverse functions with the scale inside the power

Rubi 4.17.3.0 7.5.1 #9 and #10 take the constant `c` out of a power in the new integral, for example `(sech(y)/c)^m = sech(y)^m/c^m`, for an integer `m` or `c > 0`.
The variants `ScaleInsidePower` keep it inside, and then nothing is asked of `m` or of the sign of `c`, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `(sech(y)/c)^m` in place of `sech(y)^m/c^m` in the new integral: no condition on `m`, nor on the sign of `c`. -/
def rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower : CalculusRule := { rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution with
  id := rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app2 .mul (.pow (.app2 .mul (.pow (.var "c") (.int (-1))) (.app1 .sech (.var "x"))) (.var "m")) (.app1 .sech (.var "x")))) (.app1 .tanh (.var "x"))))]
  conditions := []
  description := "Rubi 4.17.3.0 7.5.1 #9, with the scale c inside the power, for every m and c" }

/-- The heads `rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc' : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower.conditions rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower.body rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower.result rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower.integrals rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env _ => ?_
  simp only [rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower, rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitution]
  read_rule
  refine ⟨fun v => I.fn .arccosh ((env "c" * v))⁻¹, fun v => (-1) * (env "c" * (I.root (-1 + (env "c" * v)⁻¹) 2 * I.root (1 + (env "c" * v)⁻¹) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (-1 * (env "c")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := hc'.hasDerivAt_arccosh_reciprocal_near ic hu c0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sech_tanh_arccosh_reciprocal L.fn u0 hf
  have e1 : (env "c")⁻¹ * (env "c" * t) = t := inv_mul_cancel_left₀ c0 t
  simp only [a3, a4, e1]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero c0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root (-1 + _) 2 * I.root _ 2 = s at *
    have t0 : t ≠ 0 := right_ne_zero_of_mul u0
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower.heads rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower.heads], fun E _ => rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E) (ArccoshValueLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower.heads rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower.heads], fun E _ => rubi07_05_01Rule009XPowerTimesPowerOfLinearInArcsechSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E) (ArccoshValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

/-- `(csch(y)/c)^m` in place of `csch(y)^m/c^m` in the new integral: no condition on `m`, nor on the sign of `c`. -/
def rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower : CalculusRule := { rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution with
  id := rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app2 .mul (.pow (.app2 .mul (.pow (.var "c") (.int (-1))) (.app1 .csch (.var "x"))) (.var "m")) (.app1 .csch (.var "x")))) (.app1 .coth (.var "x"))))]
  conditions := []
  description := "Rubi 4.17.3.0 7.5.1 #10, with the scale c inside the power, for every m and c" }

/-- The heads `rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower.conditions rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower.body rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower.result rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower.integrals rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env _ => ?_
  simp only [rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower, rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitution]
  read_rule
  refine ⟨fun v => I.fn .arcsinh ((env "c" * v))⁻¹, fun v => (-1) * (env "c" * (I.root (1 + ((env "c" * v))⁻¹ ^ 2) 2 * (env "c" * v) ^ 2)⁻¹), fun _ => (-1 * (env "c")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh ((env "c" * t))⁻¹ := by tauto
  have u0 : (env "c" * t) ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have hu : HasDerivAt (fun v => (env "c" * v)) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arcsinh_reciprocal hu u0 hf
  obtain ⟨a1, a2, a3, a4⟩ := V.csch_coth_arcsinh_reciprocal L.fn u0 hf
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

theorem rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower.heads rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower.heads], fun E _ => rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower.heads rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower.heads], fun E _ => rubi07_05_01Rule010XPowerTimesPowerOfLinearInArccschSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
