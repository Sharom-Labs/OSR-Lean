module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_02.StatedRules001To016
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula

/-!
# Substitutions by inverse functions with the scale inside the power

Rubi 4.17.3.0 5.5.2 #9 and #10 take the constant `d` out of a power in the new integral, for example `((d e - c f + f sec(y))/d)^m = (d e - c f + f sec(y))^m/d^m`, for an integer `m` or `d > 0`.
The variants `ScaleInsidePower` keep it inside, and then nothing is asked of `m` or of the sign of `d`, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `((d e - c f + f sec(y))/d)^m` in place of `(d e - c f + f sec(y))^m/d^m` in the new integral: no condition on `m`, nor on the sign of `d`. -/
def rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower : CalculusRule := { rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution with
  id := rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .sec (.var "x"))) (.app1 .tan (.var "x"))) (.pow (.app2 .mul (.pow (.var "d") (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .mul (.var "f") (.app1 .sec (.var "x"))))) (.var "m"))))]
  conditions := [.ne (.var "d") (.int 0)]
  description := "Rubi 4.17.3.0 5.5.2 #9, with the scale d inside the power, for every m and d" }

/-- The heads `rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower.conditions rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower.body rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower.result rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower.integrals rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower, rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have d0 := hc
  refine ⟨fun v => I.fn .arccos ((env "c" + env "d" * v))⁻¹, fun v => 1 * (env "d" * (I.root (1 - ((env "c" + env "d" * v))⁻¹ ^ 2) 2 * (env "c" + env "d" * v) ^ 2)⁻¹), fun _ => (1 * (env "d")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos ((env "c" + env "d" * t))⁻¹ := by tauto
  have u0 : (env "c" + env "d" * t) ≠ 0 := by tauto
  have hu : HasDerivAt (fun v => (env "c" + env "d" * v)) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arccos_reciprocal_near hu d0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sec_tan_arccos_reciprocal L.fn u0 hf
  have e1 : (env "d")⁻¹ * (env "d" * env "e" + -1 * env "c" * env "f" + env "f" * (env "c" + env "d" * t)) = env "e" + env "f" * t := by
    field_simp; ring
  simp only [a3, a4, e1]
  refine ⟨hd, mul_ne_zero one_ne_zero (mul_ne_zero d0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    clear e1 hd hu
    generalize (env "c" + env "d" * t) = w at *
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower.heads rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower.heads], fun E _ => rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower.heads rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower.heads], fun E _ => rubi05_05_02Rule009LinearPowerTimesPowerOfLinearInArcsecOfLinearSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

/-- `((d e - c f + f csc(y))/d)^m` in place of `(d e - c f + f csc(y))^m/d^m` in the new integral: no condition on `m`, nor on the sign of `d`. -/
def rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower : CalculusRule := { rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution with
  id := rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .csc (.var "x"))) (.app1 .cot (.var "x"))) (.pow (.app2 .mul (.pow (.var "d") (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .mul (.var "f") (.app1 .csc (.var "x"))))) (.var "m"))))]
  conditions := [.ne (.var "d") (.int 0)]
  description := "Rubi 4.17.3.0 5.5.2 #10, with the scale d inside the power, for every m and d" }

/-- The heads `rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower.conditions rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower.body rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower.result rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower.integrals rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower, rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have d0 := hc
  refine ⟨fun v => I.fn .arcsin ((env "c" + env "d" * v))⁻¹, fun v => (-1) * (env "d" * (I.root (1 - ((env "c" + env "d" * v))⁻¹ ^ 2) 2 * (env "c" + env "d" * v) ^ 2)⁻¹), fun _ => (-1 * (env "d")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin ((env "c" + env "d" * t))⁻¹ := by tauto
  have u0 : (env "c" + env "d" * t) ≠ 0 := by tauto
  have hu : HasDerivAt (fun v => (env "c" + env "d" * v)) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arcsin_reciprocal_near hu d0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.csc_cot_arcsin_reciprocal L.fn u0 hf
  have e1 : (env "d")⁻¹ * (env "d" * env "e" + -1 * env "c" * env "f" + env "f" * (env "c" + env "d" * t)) = env "e" + env "f" * t := by
    field_simp; ring
  simp only [a3, a4, e1]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero d0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))), hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    clear e1 hd hu
    generalize (env "c" + env "d" * t) = w at *
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower.heads rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower.heads], fun E _ => rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower.heads rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower.heads], fun E _ => rubi05_05_02Rule010LinearPowerTimesPowerOfLinearInArccscOfLinearSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
