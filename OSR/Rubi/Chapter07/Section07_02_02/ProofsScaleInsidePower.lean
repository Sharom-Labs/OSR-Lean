module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_02.StatedRule004
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.Toolkit.WeightedArccosh
import OSR.Toolkit.WeightedInverseFunction

/-!
# Substitutions by inverse functions with the scale inside the power

Rubi 4.17.3.0 7.2.2 #4 takes the constant `c` out of a power in the new integral, `(cosh((y - a)/b)/c)^(m - 1) = cosh((y - a)/b)^(m - 1)/c^(m - 1)`, for an integer `m` or `c > 0`.
The variant `ScaleInsidePower` keeps it inside, and then nothing is asked of `m` or of the sign of `c`, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `(cosh((y - a)/b)/c)^(m - 1)` in place of `cosh((y - a)/b)^(m - 1)/c^(m - 1)` in the new integral: no condition on `m`, nor on the sign of `c`. -/
def rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower : CalculusRule := { rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution with
  id := rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.pow (.app2 .mul (.pow (.var "c") (.int (-1))) (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1))))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.int 2)))))))]
  conditions := [.ne (.app2 .add (.var "n") (.int 1)) (.int 0), .ne (.var "b") (.int 0)]
  description := "Rubi 4.17.3.0 7.2.2 #4, with the scale c inside the power, for every m and c" }

/-- The heads `rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (cc : ArccoshDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) (V : ArccoshValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.conditions rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.body rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.result rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.integrals rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.substs := by
  refine L.substitution_holds_of_open_map_with_boundary_term hM fun env hc => ?_
  simp only [rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower, rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hn, b0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (env "c" * v),
    fun v => env "b" * ((I.root (-1 + env "c" * v) 2)⁻¹ * (I.root (1 + env "c" * v) 2)⁻¹ * env "c"),
    fun v => (env "b" ^ 2 * env "c" ^ 2 * (env "n" + 1))⁻¹,
    fun v => P.pow v (env "m") * (I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) *
      P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n" + 1) * (env "b" * env "c" * (env "n" + 1))⁻¹,
    fun v => P.pow v (env "m") * P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n") -
      (env "b" ^ 2 * env "c" ^ 2 * (env "n" + 1))⁻¹ *
        (P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * v)) (env "n" + 1) *
          P.pow ((env "c")⁻¹ * (env "c" * v)) (env "m" + -1 * 1) * (env "m" + -1 * (env "m" + 1) * (env "c" * v) ^ 2) *
          (env "b" * ((I.root (-1 + env "c" * v) 2)⁻¹ * (I.root (1 + env "c" * v) 2)⁻¹ * env "c"))),
    fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have hx : P.powDefined t (env "m") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") := by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by
    simpa using (hasDerivAt_id' t).const_mul (env "c")
  have B0 := cc.ne _ _ _ hNN hu c0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne_zero g2 A0
  have rB := L.root_ne_zero g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have t0 := L.pow.ne_zero _ _ hx
  have w0 := L.pow.ne_zero _ _ hw
  have hd := (((cc.arccosh _ hf B0).comp t hu).const_mul (env "b")).const_add (env "a")
  have a2 := V.cosh_arccosh _ hf
  have e0 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arccosh (env "c" * t)) * (env "b")⁻¹ =
      I.fn .arccosh (env "c" * t) := by
    field_simp
    ring
  have e1 : (env "c")⁻¹ * (env "c" * t) = t := inv_mul_cancel_left₀ c0 t
  obtain ⟨x5, x6⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)
  obtain ⟨w1, w2⟩ := IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)
  have sS := cc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hNN
  have H := IsArccoshWeightAt.of_quadratic_radicand (d := 1) (e := -env "c" ^ 2) L cc c0 hNN (by ring)
    (by
      rw [show 1 + -env "c" ^ 2 * t ^ 2 = -((1 + env "c" * t) * (-1 + env "c" * t)) by ring]
      exact neg_ne_zero.2 (mul_ne_zero A0 B0)) w0
  have hp := L.hasDerivAt_pow_comp (hasDerivAt_id' t) (.inr hx)
  have xe := L.pow.pow_add_int t (env "m") (-1) t0
  simp only [Int.cast_neg, Int.cast_one, zpow_neg, zpow_one] at xe
  have D := (H.hasDerivAt_factor_mul_weight_pow (hp.fun_mul sS.2) hw 1 (by push_cast; ring : env "n" + 1 = _)).mul_const
    (env "b" * env "c" * (env "n" + 1))⁻¹
  simp only [e0, a2]
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0), hasDerivAt_const _ _,
    D.congr_deriv ?_, ?_⟩
  · clear D hd hp hN hNN ht sS H
    beta_reduce
    simp only [xe, x6, e1, w2, zpow_neg, zpow_one]
    have X0 := L.alg.ne_zero _ _ hx
    generalize P.pow t (env "m") = X at *
    generalize P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * t)) (env "n") = N at *
    generalize env "a" + env "b" * I.fn .arccosh (env "c" * t) = W at *
    generalize I.root (1 + env "c" * t) 2 = A at *
    generalize I.root (-1 + env "c" * t) 2 = B at *
    field_simp
    simp only [sA, sB]
    ring
  repeat' apply And.intro
  all_goals first
  | assumption
  | (rw [e1]; exact x5)
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)
  | tauto
  | ring

theorem rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads], fun E _ => rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E) (InverseFunctionDerivativeLaws.real_with_heads E) ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower.heads], fun E _ => rubi07_02_02Rule004XPowerTimesPowerOfLinearInArccoshSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) (InverseFunctionDerivativeLaws.complex_with_heads E) ⟨ArccoshValueLaws.complex.cosh_arccosh, ArccoshValueLaws.complex.sinh_arccosh⟩ nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
