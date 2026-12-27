module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules097To107WithPowersOfXAndQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules109To127WithPowersOfQuadraticBinomial
public import OSR.Toolkit.ArctanhValues
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSecantSubstitution

/-!
# Substitution by the inverse hyperbolic tangent with the constants inside the powers

Rubi 4.17.3.0 7.3.4 #107 and #109 take the constants `c` and `d` out of the powers of `x` and `d + e x^2`, for integer or half-integer exponents or `d > 0`.
The variants `ScaleInsidePower` keep them inside, and then nothing is asked of the exponents, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `(sinh(y)/(c cosh(y)))^m (d/cosh(y)^2)^q/cosh(y)^2` in place of `d^q sinh(y)^m/(c^(m + 1) cosh(y)^(m + 2 (q + 1)))` in the new integral: no condition on `m` and `q`. -/
def rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower : CalculusRule := { rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution with
  id := rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.pow (.var "c") (.int (-1))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app1 .sinh (.var "x")) (.pow (.app2 .mul (.var "c") (.app1 .cosh (.var "x"))) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.pow (.app1 .cosh (.var "x")) (.int 2)) (.int (-1)))) (.var "q"))) (.pow (.pow (.app1 .cosh (.var "x")) (.int 2)) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .ne (.var "c") (.int 0)]
  description := "Rubi 4.17.3.0 7.3.4 #107, with the constants c and d inside the powers, for every m and q" }

/-- The heads `rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : ArctanhValues I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower.conditions rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower.body rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower.result rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower.integrals rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower, rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he', c0⟩ := hc
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  refine ⟨fun v => I.fn .arctanh (env "c" * v), fun v => (1 + -(env "c" * v) ^ 2)⁻¹ * env "c", fun _ => (env "c")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arctanh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne_zero hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctanh _ hf).comp t hu
  have a1 := V.sinh _ hf
  have a2 := V.cosh _ hf
  set s := I.root (1 + -(env "c" * t) ^ 2) 2 with hs0
  have B0 : I.fn .cosh (I.fn .arctanh (env "c" * t)) ≠ 0 := by
    rw [a2]
    exact inv_ne_zero r0
  have eU : env "d" * (I.fn .cosh (I.fn .arctanh (env "c" * t)) ^ 2)⁻¹ = env "d" + env "e" * t ^ 2 := by
    rw [a2, inv_pow, s2, he]
    field_simp
  have eX : I.fn .sinh (I.fn .arctanh (env "c" * t)) * (env "c" * I.fn .cosh (I.fn .arctanh (env "c" * t)))⁻¹ = t := by
    rw [a1, a2]
    field_simp
  have r2 := mul_ne_zero (inv_ne_zero r1) c0
  have B2 := pow_ne_zero 2 B0
  have cB := mul_ne_zero c0 B0
  simp only [eU, eX]
  refine ⟨hd, r2, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | tauto
  | (rw [a2, ← s2]
     field_simp)

theorem rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower.heads rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower.heads], fun E _ => rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower.heads rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower.heads], fun E _ => rubi07_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

/-- `(cosh(y)/(c sinh(y)))^m (-d/sinh(y)^2)^q/sinh(y)^2` in place of `(-d)^q cosh(y)^m/(c^(m + 1) sinh(y)^(m + 2 (q + 1)))` in the new integral: no condition on `m` and `q`. -/
def rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower : CalculusRule := { rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution with
  id := rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app1 .cosh (.var "x")) (.pow (.app2 .mul (.var "c") (.app1 .sinh (.var "x"))) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.pow (.app1 .sinh (.var "x")) (.int 2)) (.int (-1)))) (.var "q"))) (.pow (.pow (.app1 .sinh (.var "x")) (.int 2)) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)]
  description := "Rubi 4.17.3.0 7.3.4 #109, with the constants c and d inside the powers, for every m and q" }

/-- The heads `rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : ArctanhValues I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower.conditions rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower.body rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower.result rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower.integrals rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower, rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution] at hc ⊢
  read_rule at hc ⊢
  have he' := hc
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  refine ⟨fun v => I.fn .arctanh ((env "c" * v)⁻¹), fun v => (1 + -(env "c" * v)⁻¹ ^ 2)⁻¹ * (-(env "c") / (env "c" * v) ^ 2), fun _ => -1 * (env "c")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arctanh ((env "c" * t)⁻¹) := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have h1 : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hu : HasDerivAt (fun v => (env "c" * v)⁻¹) (-(env "c") / (env "c" * t) ^ 2) t := h1.fun_inv u0
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne_zero hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctanh _ hf).comp t hu
  have a1 := V.sinh _ hf
  have a2 := V.cosh _ hf
  set s := I.root (1 + -(env "c" * t)⁻¹ ^ 2) 2 with hs0
  have B0 : I.fn .sinh (I.fn .arctanh ((env "c" * t)⁻¹)) ≠ 0 := by
    rw [a1]
    exact mul_ne_zero (inv_ne_zero u0) (inv_ne_zero r0)
  have eU : -1 * env "d" * (I.fn .sinh (I.fn .arctanh ((env "c" * t)⁻¹)) ^ 2)⁻¹ = env "d" + env "e" * t ^ 2 := by
    rw [a1, mul_pow, inv_pow, inv_pow, s2, he]
    field_simp
    ring
  have eX : I.fn .cosh (I.fn .arctanh ((env "c" * t)⁻¹)) * (env "c" * I.fn .sinh (I.fn .arctanh ((env "c" * t)⁻¹)))⁻¹ = t := by
    rw [a1, a2]
    field_simp
  have r2 := mul_ne_zero (inv_ne_zero r1) (div_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero 2 u0))
  have B2 := pow_ne_zero 2 B0
  have cB := mul_ne_zero c0 B0
  simp only [eU, eX]
  refine ⟨hd, r2, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | tauto
  | (rw [a1, ← s2]
     field_simp)

theorem rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower.heads rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower.heads], fun E _ => rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower.heads rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower.heads], fun E _ => rubi07_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitutionScaleInsidePower_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
