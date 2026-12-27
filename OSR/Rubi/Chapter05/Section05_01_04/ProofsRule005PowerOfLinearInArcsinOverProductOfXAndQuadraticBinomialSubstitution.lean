module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules001To023WithPowersOfLinearInArccosOrArcsin
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: substitution by the inverse sine and cosine -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution.conditions rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution.body rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution.result rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution.integrals rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨h1, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsin (env "c" * v), fun v => (I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => (env "d")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := hf
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (by tauto : I.fnDefined .arcsin (env "c" * v))) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne_zero hr z0
  have hd := (ic.arcsin _ hg z0).comp t hu
  have a1 := V.sin_arcsin _ hf
  have a2 := V.cos_arcsin _ hf
  have w0 : ¬t * (env "d" + env "e" * t ^ 2) = 0 := by tauto
  have t0 : t ≠ 0 := left_ne_zero_of_mul w0
  have e1 : env "d" + env "e" * t ^ 2 = env "d" * I.root (1 - (env "c" * t) ^ 2) 2 ^ 2 := by
    rw [ic.root_sq _ hr]
    linear_combination t ^ 2 * h1
  have d0 : env "d" ≠ 0 := fun h => right_ne_zero_of_mul w0 (by rw [e1, h, zero_mul])
  have k3 : ¬I.root (1 - (env "c" * t) ^ 2) 2 * (env "c" * t) = 0 := mul_ne_zero r0 (mul_ne_zero c0 t0)
  simp only [a1, a2, e1]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution.heads rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution.heads rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_04Rule005PowerOfLinearInArcsinOverProductOfXAndQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
