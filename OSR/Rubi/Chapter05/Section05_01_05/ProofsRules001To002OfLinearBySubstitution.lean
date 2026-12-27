module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: substitution by the inverse sine and cosine -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution.conditions rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution.body rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution.result rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution.integrals rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have c0 := hc
  refine ⟨fun v => I.fn .arcsin (env "c" * v), fun v => (I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => 1, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := hf
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (by tauto : I.fnDefined .arcsin (env "c" * v))) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne_zero hr z0
  have hd := (ic.arcsin _ hg z0).comp t hu
  have a1 := V.sin_arcsin _ hf
  have a2 := V.cos_arcsin _ hf
  have w0 : ¬env "d" + env "e" * t = 0 := by tauto
  have e1 : env "c" * env "d" + env "e" * (env "c" * t) = env "c" * (env "d" + env "e" * t) := by ring
  have k3 : ¬env "c" * (env "d" + env "e" * t) = 0 := mul_ne_zero c0 w0
  simp only [a1, a2, e1]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     generalize env "d" + env "e" * t = w at *
     field_simp)

theorem rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution.heads rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution.heads], fun E _ => rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution.heads rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution.heads], fun E _ => rubi05_01_05Rule001PowerOfLinearInArcsinOverLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution.conditions rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution.body rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution.result rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution.integrals rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution] at hc ⊢
  read_rule at hc ⊢
  have c0 := hc
  refine ⟨fun v => I.fn .arccos (env "c" * v), fun v => -(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => -1, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := (ic.arccos_iff _).1 hf
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto : I.fnDefined .arccos (env "c" * v))) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne_zero hr z0
  have hd := (ic.arccos _ hg z0).comp t hu
  have a1 := V.cos_arccos _ hf
  have a2 := V.sin_arccos _ hf
  have w0 : ¬env "d" + env "e" * t = 0 := by tauto
  have e1 : env "c" * env "d" + env "e" * (env "c" * t) = env "c" * (env "d" + env "e" * t) := by ring
  have k3 : ¬env "c" * (env "d" + env "e" * t) = 0 := mul_ne_zero c0 w0
  simp only [a1, a2, e1]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     generalize env "d" + env "e" * t = w at *
     field_simp)

theorem rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution.heads rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution.heads], fun E _ => rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution.heads rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution.heads], fun E _ => rubi05_01_05Rule002PowerOfLinearInArccosOverLinearSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
