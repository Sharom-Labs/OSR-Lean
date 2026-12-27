module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034
public import OSR.Toolkit.ProductsOfRoots
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionScale

/-!
# Substitutions by inverse functions with the scale inside the power

Rubi 4.17.3.0 7.2.5 #4 and #20 take the constant `c` out of a power in the new integral, for example `((c d + e cosh(y))/c)^m = (c d + e cosh(y))^m/c^m`, for an integer `m` or `c > 0`.
The variants `ScaleInsidePower` keep it inside, and then nothing is asked of `m` or of the sign of `c`, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `((c d + e cosh(y))/c)^m` in place of `(c d + e cosh(y))^m/c^m` in the new integral: no condition on `m`, nor on the sign of `c`. -/
def rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower : CalculusRule := { rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution with
  id := rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .sinh (.var "x"))) (.pow (.app2 .mul (.pow (.var "c") (.int (-1))) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.var "e") (.app1 .cosh (.var "x"))))) (.var "m"))))]
  conditions := []
  description := "Rubi 4.17.3.0 7.2.5 #4, with the scale c inside the power, for every m and c" }

/-- The heads `rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (cc : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.conditions rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.body rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.result rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.integrals rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env _ => ?_
  simp only [rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower, rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitution]
  read_rule
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (env "c")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have hz : P.powDefined (env "d" + env "e" * t) (env "m") := by tauto
  have e1 : (env "c")⁻¹ * (env "c" * env "d" + env "e" * (env "c" * t)) = env "d" + env "e" * t := by
    field_simp
  simp only [a1, a2, e1]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "d" + env "e" * t) (env "m") = X at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads], fun E _ => rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E) ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads], fun E _ => rubi07_02_05Rule004LinearPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) ⟨ArccoshValueLaws.complex.cosh_arccosh, ArccoshValueLaws.complex.sinh_arccosh⟩ nonzeroDerivativeMapsAreOpen_complex⟩

/-- `((c f + g cosh(y))/c)^m` in place of `(c f + g cosh(y))^m/c^m` in the new integral: no condition on `m`, nor on the sign of `c`. -/
def rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower : CalculusRule := { rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution with
  id := rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution.id ++ "ScaleInsidePower"
  result := (Toolkit.productExpression (Toolkit.productExpression (.int (1)) (Toolkit.powerExpression (Toolkit.productExpression (.var "c") (Toolkit.rootExpression (Toolkit.productExpression (Toolkit.productExpression (.int (-1)) (.var "d1")) (.var "d2")) (.int (2)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1",(Toolkit.productExpression (Toolkit.powerExpression (Toolkit.sumExpression (.var "a") (Toolkit.productExpression (.var "b") (.var "x"))) (.var "n")) (Toolkit.powerExpression (.app2 .mul (.pow (.var "c") (.int (-1))) (Toolkit.sumExpression (Toolkit.productExpression (.var "c") (.var "f")) (Toolkit.productExpression (.var "g") (Section07_02_05.hyperbolicCosineExpression (.var "x"))))) (.var "m"))))]
  conditions := [.eq (.app2 .add (.var "e1") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d1"))) (.int 0), .eq (.app2 .add (.var "e2") (.app2 .mul (.var "c") (.var "d2"))) (.int 0), .gt (.var "d1") (.int 0), .gt (.int 0) (.var "d2")]
  description := "Rubi 4.17.3.0 7.2.5 #20, with the scale c inside the power, for every m and c" }

/-- The heads `rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (cc : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I) (S : ProductsOfRoots I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.conditions rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.body rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.result rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.integrals rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower, rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨h₁, h₂, p1, p2⟩ := hc
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (env "c" * I.root (-1 * env "d1" * env "d2") 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  replace h₁ : env "e1" = env "c" * env "d1" := by linear_combination h₁
  replace h₂ : env "e2" = -1 * env "c" * env "d2" := by linear_combination h₂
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
  have hz : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  have e1 : (env "c")⁻¹ * (env "c" * env "f" + env "g" * (env "c" * t)) = env "f" + env "g" * t := by
    field_simp
  have hr : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
  obtain ⟨p3, p4⟩ := S.neg_mul_pos _ _ p1 p2
  obtain ⟨q1, q2, q3⟩ := split_root_const L p1 p3 p4 hr hr2 (by rw [h₁]; ring) (by rw [h₂]; ring) g2 g1 A0 B0
  simp only [q3, a2, e1]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | tauto
  | (clear hd hu hN hNN ht
     generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
     generalize I.root (-1 * env "d1" * env "d2") 2 = s1 at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.heads rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.heads], fun E _ => rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E) ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.heads rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower.heads], fun E _ => rubi07_02_05Rule020LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) ⟨ArccoshValueLaws.complex.cosh_arccosh, ArccoshValueLaws.complex.sinh_arccosh⟩ (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
