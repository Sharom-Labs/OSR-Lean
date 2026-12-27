module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
public import OSR.Toolkit.ProductsOfRoots
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.WeightedArccosh

/-!
# Substitutions by inverse functions with the scale inside the power

Rubi 4.17.3.0 7.2.4 #39, #40 and #46 take the constant `c` out of a power in the new integral, for example `(cosh(y)/c)^m = cosh(y)^m/c^m`, for an integer `m` or `c > 0`.
The variants `ScaleInsidePower` keep it inside, and then nothing is asked of `m` or of the sign of `c`, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `(cosh(y)/c)^m` in place of `cosh(y)^m/c^m` in the new integral: no condition on `m`, nor on the sign of `c`. -/
def rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower : CalculusRule := { rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitution with
  id := rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitution.id ++ "ScaleInsidePower"
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 1) (.pow (.var "c") (.int (-1)))) (Toolkit.productExpression (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.variableExpression "x"))) (Toolkit.integerExpression 2)) (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.integerExpression (-1)) (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.variableExpression "x"))) (Toolkit.integerExpression 2))) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "d") (Toolkit.productExpression (Toolkit.variableExpression "e") (Toolkit.powerExpression (Toolkit.variableExpression "x") (Toolkit.integerExpression 2)))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1))))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "x"))) (Toolkit.variableExpression "n")) (Toolkit.powerExpression (.app2 .mul (.pow (.var "c") (.int (-1))) (.app1 .cosh (Toolkit.variableExpression "x"))) (Toolkit.variableExpression "m"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)]
  description := "Rubi 4.17.3.0 7.2.4 #39, with the scale c inside the power, for every m and c" }

/-- The heads `rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (cc : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.conditions rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.body rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.result rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.integrals rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower, rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  have he := hc
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (env "c")⁻¹ * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have B0 := cc.ne _ _ _ hNN hu c0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne_zero g2 A0
  have rB := L.root_ne_zero g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have hx : P.powDefined t (env "m") := by tauto
  have e1 : (env "c")⁻¹ * (env "c" * t) = t := inv_mul_cancel_left₀ c0 t
  have hr : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 := ic.radicand_ne_zero_of_root_ne_zero hr Y1
  have sR := hasLogarithmicDerivativeAt_root_quadratic cc ic L c0 hNN he hr Y0
  have sS := cc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hNN
  simp only [a2, e1]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, (((sS.mul sR.inv).hasDerivAt_zero (by ring)).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.cosh_def _
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = s1 at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads], fun E _ => rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E) ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads], fun E _ => rubi07_02_04Rule039XPowerTimesPowerOfLinearInArccoshOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E) ⟨ArccoshValueLaws.complex.cosh_arccosh, ArccoshValueLaws.complex.sinh_arccosh⟩ nonzeroDerivativeMapsAreOpen_complex⟩

/-- `(cosh(y)/c)^m` in place of `cosh(y)^m/c^m` in the new integral: no condition on `m`, nor on the sign of `c`. -/
def rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower : CalculusRule := { rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution with
  id := rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution.id ++ "ScaleInsidePower"
  result := (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.productExpression (Toolkit.integerExpression 1) (.pow (.var "c") (.int (-1)))) (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.integerExpression 1) (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.variableExpression "x"))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "d1") (Toolkit.productExpression (Toolkit.variableExpression "e1") (Toolkit.variableExpression "x"))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1))))) (Toolkit.productExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.integerExpression (-1)) (Toolkit.productExpression (Toolkit.variableExpression "c") (Toolkit.variableExpression "x"))) (Toolkit.integerExpression 2)) (Toolkit.powerExpression (Toolkit.rootExpression (Toolkit.sumExpression (Toolkit.variableExpression "d2") (Toolkit.productExpression (Toolkit.variableExpression "e2") (Toolkit.variableExpression "x"))) (Toolkit.integerExpression 2)) (Toolkit.integerExpression (-1))))) (Toolkit.variableExpression "osrIntegral1"))
  integrals := [("osrIntegral1", (Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (Toolkit.variableExpression "a") (Toolkit.productExpression (Toolkit.variableExpression "b") (Toolkit.variableExpression "x"))) (Toolkit.variableExpression "n")) (Toolkit.powerExpression (.app2 .mul (.pow (.var "c") (.int (-1))) (.app1 .cosh (Toolkit.variableExpression "x"))) (Toolkit.variableExpression "m"))))]
  conditions := [.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1")), .eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2"))]
  description := "Rubi 4.17.3.0 7.2.4 #40, with the scale c inside the power, for every m and c" }

/-- The heads `rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (cc : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.conditions rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.body rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.result rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.integrals rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower, rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨h₁, h₂⟩ := hc
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (env "c")⁻¹ * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2)⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have B0 := cc.ne _ _ _ hNN hu c0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne_zero g2 A0
  have rB := L.root_ne_zero g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have hx : P.powDefined t (env "m") := by tauto
  have e1 : (env "c")⁻¹ * (env "c" * t) = t := inv_mul_cancel_left₀ c0 t
  have hr : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
  have Y1 : I.root (env "d1" + env "e1" * t) 2 * I.root (env "d2" + env "e2" * t) 2 ≠ 0 := by tauto
  have Z1 := left_ne_zero_of_mul Y1
  have Z2 := right_ne_zero_of_mul Y1
  have sR := hasLogarithmicDerivativeAt_root_linear_mul_root_linear cc ic L c0 hNN h₁ h₂ hr hr2 (ic.radicand_ne_zero_of_root_ne_zero hr Z1) (ic.radicand_ne_zero_of_root_ne_zero hr2 Z2)
  have sS := cc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hNN
  simp only [a2, e1]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, (((sS.mul sR.inv).hasDerivAt_zero (by ring)).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.cosh_def _
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize I.root (env "d1" + env "e1" * t) 2 = s1 at *
     generalize I.root (env "d2" + env "e2" * t) 2 = s2 at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.heads rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.heads], fun E _ => rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E) ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.heads rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.heads], fun E _ => rubi07_02_04Rule040XPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E) ⟨ArccoshValueLaws.complex.cosh_arccosh, ArccoshValueLaws.complex.sinh_arccosh⟩ nonzeroDerivativeMapsAreOpen_complex⟩

/-- `(cosh((y - a)/b)/c)^m` in place of `cosh((y - a)/b)^m/c^m` in the new integral: no condition on `m`, nor on the sign of `c`. -/
def rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower : CalculusRule := { rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitution with
  id := rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.int (-1))))) (.app2 .mul (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p")) (.pow (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app2 .mul (.pow (.var "c") (.int (-1))) (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1))))))) (.var "m"))) (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))))]
  conditions := [.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1")), .eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2")), .ne (.var "b") (.int 0)]
  description := "Rubi 4.17.3.0 7.2.4 #46, with the scale c inside the power, for every m and c" }

/-- The heads `rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (cc : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I)
    (R : PowersOfRoots I P) (S : ProductsOfRoots I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.conditions rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.body rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.result rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.integrals rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower, rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨h₁, h₂, b0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (env "c" * v), fun v => env "b" * ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (env "b" * env "c")⁻¹ * (P.pow (env "d1" + env "e1" * v) (env "p") * P.pow (env "d2" + env "e2" * v) (env "p") * (P.pow (1 + env "c" * v) (env "p") * P.pow (-1 + env "c" * v) (env "p"))⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have B0 := cc.ne _ _ _ hNN hu c0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne_zero g2 A0
  have rB := L.root_ne_zero g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := ((cc.arccosh _ hf B0).comp t hu).const_mul (env "b") |>.const_add (env "a")
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have e0 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arccosh (env "c" * t)) * (env "b")⁻¹ = I.fn .arccosh (env "c" * t) := by
    field_simp
    ring
  have hx : P.powDefined t (env "m") := by tauto
  have e1 : (env "c")⁻¹ * (env "c" * t) = t := inv_mul_cancel_left₀ c0 t
  have hy : P.powDefined (env "d1" + env "e1" * t) (env "p") := by tauto
  have hy2 : P.powDefined (env "d2" + env "e2" * t) (env "p") := by tauto
  have H := IsArccoshWeightAt.of_two_linear_radicands (a := 1) (b := 0) L cc c0 hNN h₁ h₂ (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hy2) (by simp)
  obtain ⟨h1, -⟩ := cc.arccosh_factors_defined_and_hasDerivAt L c0 hNN
  have E1 := L.alg.ne_zero _ _ (h1 (env "p")).1
  have E2 := L.alg.ne_zero _ _ (h1 (env "p")).2
  obtain ⟨c1, c2⟩ := S.pow_two_mul_add_one R L g1 g2 B0 A0 (rfl : 2 * env "p" + 1 = _)
  simp only [e0, c2, a1, a2, e1]
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0), ((H.factor ⟨hy, hy2⟩).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | exact (h1 _).1
  | exact (h1 _).2
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize P.pow (1 + env "c" * t) (env "p") = E1 at *
     generalize P.pow (-1 + env "c" * t) (env "p") = E2 at *
     generalize P.pow (env "d1" + env "e1" * t) (env "p") = D at *
     generalize P.pow (env "d2" + env "e2" * t) (env "p") = D2 at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads], fun E _ => rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E) ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads], fun E _ => rubi07_02_04Rule046XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) ⟨ArccoshValueLaws.complex.cosh_arccosh, ArccoshValueLaws.complex.sinh_arccosh⟩ (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
