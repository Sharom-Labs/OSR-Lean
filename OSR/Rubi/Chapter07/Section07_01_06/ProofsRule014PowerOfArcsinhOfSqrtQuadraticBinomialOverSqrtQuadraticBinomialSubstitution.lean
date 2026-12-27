module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_06.StatedRules001To016
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: `arcsinh(√(-1 + b x²))^n/√(-1 + b x²)`

`u = √(-1 + b x²)`, and `√(b x²)/(b x)` is locally constant. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.conditions rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.body rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.result rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.integrals rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => I.root (-1 + env "b" * v ^ 2) 2, fun v => env "b" * v * (I.root (-1 + env "b" * v ^ 2) 2)⁻¹,
    fun v => I.root (env "b" * v ^ 2) 2 * (env "b" * v)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht _ => ?_⟩
  have hN : I.fnDefined .arcsinh (I.root (-1 + env "b" * t ^ 2) 2) := by tauto
  have hy : I.rootDefined (-1 + env "b" * t ^ 2) 2 := by tauto
  have r0 : I.root (-1 + env "b" * t ^ 2) 2 ≠ 0 := by tauto
  have y0 := ic.radicand_ne_zero_of_root_ne_zero hy r0
  have rs := ic.root_sq _ hy
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hN
  have e1 : 1 + I.root (-1 + env "b" * t ^ 2) 2 ^ 2 = env "b" * t ^ 2 := by
    rw [rs]
    ring
  rw [e1] at hr z0
  have s0 := ic.root_ne_zero hr z0
  have ss := ic.root_sq _ hr
  have t0 : t ≠ 0 := fun h => z0 (by rw [h]; ring)
  have dv : HasDerivAt (fun v => env "b" * v ^ 2) (env "b" * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (env "b")
  have d1 := (ic.root _ hy y0).comp t (dv.const_add (-1))
  have d2 := (ic.root _ hr z0).comp t dv
  have d3 : HasDerivAt (fun v => (env "b" * v)⁻¹) (-(env "b") * ((env "b" * t) ^ 2)⁻¹) t :=
    (((hasDerivAt_id' t).const_mul (env "b")).fun_inv (mul_ne_zero hc t0)).congr_deriv (by
      rw [mul_one, div_eq_mul_inv])
  simp only [e1]
  refine ⟨d1.congr_deriv (by field_simp), mul_ne_zero (mul_ne_zero hc t0) (inv_ne_zero r0),
    (d2.fun_mul d3).congr_deriv ?_, ?_⟩
  · clear d1 d2 d3 dv
    simp only [Function.comp_apply]
    generalize I.root (env "b" * t ^ 2) 2 = s at *
    field_simp
    rw [ss]
    ring
  clear d1 d2 d3 dv
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (simp only [mul_eq_zero]; tauto)
  | (generalize I.root (env "b" * t ^ 2) 2 = s at *
     generalize I.root (-1 + env "b" * t ^ 2) 2 = r at *
     field_simp)

theorem rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi07_01_06Rule014PowerOfArcsinhOfSqrtQuadraticBinomialOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
