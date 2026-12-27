module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules001To032
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseHyperbolicSecant
import OSR.Toolkit.ReductionScale

/-!
# Substitutions by inverse functions with the scale inside the power

Rubi 4.17.3.0 7.5.2 #11 and #12 take the constant `d` out of a power in the new integral, for example `((d e - c f + f sech(y))/d)^m = (d e - c f + f sech(y))^m/d^m`, for an integer `m` or `d > 0`.
The variants `ScaleInsidePower` keep it inside, and then nothing is asked of `m` or of the sign of `d`, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `((d e - c f + f sech(y))/d)^m` in place of `(d e - c f + f sech(y))^m/d^m` in the new integral: no condition on `m`, nor on the sign of `d`. -/
def rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower : CalculusRule := { rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution with
  id := rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .sech (.var "x"))) (.app1 .tanh (.var "x"))) (.pow (.app2 .mul (.pow (.var "d") (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .mul (.var "f") (.app1 .sech (.var "x"))))) (.var "m"))))]
  conditions := [.ne (.var "d") (.int 0)]
  description := "Rubi 4.17.3.0 7.5.2 #11, with the scale d inside the power, for every m and d" }

/-- The heads `rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc' : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower.conditions rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower.body rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower.result rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower.integrals rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower, rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have d0 := hc
  refine ⟨fun v => I.fn .arccosh (env "c" + env "d" * v)⁻¹,
    fun v => (-1) * (env "d" * ((I.root (-1 + (env "c" + env "d" * v)⁻¹) 2 * I.root (1 + (env "c" + env "d" * v)⁻¹) 2) * (env "c" + env "d" * v) ^ 2)⁻¹),
    fun _ => (-1 * (env "d")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" + env "d" * t)⁻¹ := by tauto
  have u0 : env "c" + env "d" * t ≠ 0 := by tauto
  have hu : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  obtain ⟨s0, hd⟩ := hc'.hasDerivAt_arccosh_reciprocal_near ic hu d0 u0 (hN.mono fun v hv => by tauto)
  obtain ⟨a1, a2, a3, a4⟩ := V.sech_tanh_arccosh_reciprocal L.fn u0 hf
  have e1 : (env "d")⁻¹ * (env "d" * env "e" + -1 * env "c" * env "f" + env "f" * (env "c" + env "d" * t)) = env "e" + env "f" * t := by
    field_simp; ring
  simp only [a3, a4, e1]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero d0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))),
    hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root (-1 + _) 2 * I.root _ 2 = s at *
    generalize env "c" + env "d" * t = u at *
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower.heads rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower.heads], fun E _ => rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E) (ArccoshValueLaws.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower.heads rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower.heads], fun E _ => rubi07_05_02Rule011LinearPowerTimesPowerOfLinearInArcsechOfLinearSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E) (ArccoshValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

/-- `((d e - c f + f csch(y))/d)^m` in place of `(d e - c f + f csch(y))^m/d^m` in the new integral: no condition on `m`, nor on the sign of `d`. -/
def rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower : CalculusRule := { rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution with
  id := rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .csch (.var "x"))) (.app1 .coth (.var "x"))) (.pow (.app2 .mul (.pow (.var "d") (.int (-1))) (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .mul (.var "f") (.app1 .csch (.var "x"))))) (.var "m"))))]
  conditions := [.ne (.var "d") (.int 0)]
  description := "Rubi 4.17.3.0 7.5.2 #12, with the scale d inside the power, for every m and d" }

/-- The heads `rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower.conditions rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower.body rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower.result rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower.integrals rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower, rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have d0 := hc
  refine ⟨fun v => I.fn .arcsinh (env "c" + env "d" * v)⁻¹,
    fun v => (-1) * (env "d" * (I.root (1 + (env "c" + env "d" * v)⁻¹ ^ 2) 2 * (env "c" + env "d" * v) ^ 2)⁻¹),
    fun _ => (-1 * (env "d")⁻¹), fun _ => rfl, fun _ _ => rfl, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" + env "d" * t)⁻¹ := by tauto
  have u0 : env "c" + env "d" * t ≠ 0 := by tauto
  have hu : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  obtain ⟨s0, hd⟩ := ic.hasDerivAt_arcsinh_reciprocal hu u0 hf
  obtain ⟨a1, a2, a3, a4⟩ := V.csch_coth_arcsinh_reciprocal L.fn u0 hf
  have e1 : (env "d")⁻¹ * (env "d" * env "e" + -1 * env "c" * env "f" + env "f" * (env "c" + env "d" * t)) = env "e" + env "f" * t := by
    field_simp; ring
  simp only [a3, a4, e1]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero d0 (inv_ne_zero (mul_ne_zero s0 (pow_ne_zero 2 u0)))),
    hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  rotate_left 2
  · generalize I.root _ 2 = s at *
    generalize env "c" + env "d" * t = u at *
    field_simp
  all_goals
    repeat' apply And.intro
    all_goals tauto

theorem rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower.heads rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower.heads], fun E _ => rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower.heads rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower.heads], fun E _ => rubi07_05_02Rule012LinearPowerTimesPowerOfLinearInArccschOfLinearSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
