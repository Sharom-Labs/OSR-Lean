module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules039To060OfXPowerOverSqrtQuadraticBinomialAndGeneralForms
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.WeightedInverseFunction

/-!
# Substitutions by inverse functions with the scale inside the power

Rubi 4.17.3.0 5.1.4 #41 takes the constant `c` out of a power in the new integral, `(sin(y)/c)^m = sin(y)^m/c^m`, for an integer `m` or `c > 0`.
The variant `ScaleInsidePower` keeps it inside, and then nothing is asked of `m` or of the sign of `c`, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `(sin(y)/c)^m` in place of `sin(y)^m/c^m` in the new integral: no condition on `m`, nor on the sign of `c`. -/
def rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower : CalculusRule := { rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution with
  id := rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.pow (.app2 .mul (.pow (.var "c") (.int (-1))) (.app1 .sin (.var "x"))) (.var "m"))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .ne (.var "c") (.int 0)]
  description := "Rubi 4.17.3.0 5.1.4 #41, with the scale c inside the power, for every m and c" }

/-- The heads `rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.conditions rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.body rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.result rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.integrals rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower, rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsin (env "c" * v), fun v => (I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c",
    fun v => (env "c")⁻¹ * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := hf
  have hNf : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (env "c" * v) := hN.mono fun v hv => by tauto
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (by tauto : I.fnDefined .arcsin (env "c" * v))) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne_zero hr z0
  have hd := (ic.arcsin _ hg z0).comp t hu
  have a1 := V.sin_arcsin _ hf
  have a2 := V.cos_arcsin _ hf
  have hx : P.powDefined t (env "m") := by tauto
  have e1 : (env "c")⁻¹ * (env "c" * t) = t := inv_mul_cancel_left₀ c0 t
  have eQ : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 - (env "c" * t) ^ 2) := by ring
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 := ic.radicand_ne_zero_of_root_ne_zero hy Y1
  have H := IsInverseFunctionWeightAt.arcsin (a := 1) (b := 0) L ic he hNf Y0 (by simp)
  simp only [eQ, a1, e1]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, ((H.hasDerivAt_zero_root_ratio_inv hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = s1 at *
     field_simp)

theorem rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads], fun E _ => rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads], fun E _ => rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
