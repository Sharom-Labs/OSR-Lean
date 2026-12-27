module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.WeightedInverseFunction

/-!
# Substitutions by inverse functions with the scale inside the power

Rubi 4.17.3.0 7.1.4 #21 takes the constant `c` out of a power in the new integral, `(sinh(y)/c)^m = sinh(y)^m/c^m`, for an integer `m` or `c > 0`.
The variant `ScaleInsidePower` keeps it inside, and then nothing is asked of `m` or of the sign of `c`, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `(sinh(y)/c)^m` in place of `sinh(y)^m/c^m` in the new integral: no condition on `m`, nor on the sign of `c`. -/
def rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower : CalculusRule := { rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution with
  id := rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.pow (.app2 .mul (.pow (.var "c") (.int (-1))) (.app1 .sinh (.var "x"))) (.var "m"))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")), .ne (.var "c") (.int 0)]
  description := "Rubi 4.17.3.0 7.1.4 #21, with the scale c inside the power, for every m and c" }

/-- The heads `rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.conditions rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.body rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.result rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.integrals rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower, rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsinh (env "c" * v), fun v => (I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c"),
    fun v => (env "c")⁻¹ * (I.root (1 + env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have hx : P.powDefined t (env "m") := by tauto
  have e1 : (env "c")⁻¹ * (env "c" * t) = t := inv_mul_cancel_left₀ c0 t
  have hN0 : I.fnDefined .arcsinh (env "c" * t) := hf
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 := ic.radicand_ne_zero_of_root_ne_zero hy Y1
  have H := IsInverseFunctionWeightAt.arcsinh (a := 1) (b := 0) L ic he hN0 Y0 (by simp)
  have eQ : 1 + env "c" ^ 2 * t ^ 2 = (1 + (env "c" * t) ^ 2) := by ring
  simp only [eQ, a1, e1]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, ((H.hasDerivAt_zero_root_ratio_inv hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = s1 at *
     field_simp)

theorem rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads], fun E _ => rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower.heads], fun E _ => rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
