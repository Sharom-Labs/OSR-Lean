module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_02.StatedRules003To016
public import OSR.Toolkit.SubstitutionDomain
public import OSR.Toolkit.ExactConditionRange
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.2: substitution by the inverse cosine -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (F : TrigAndExpLaws I)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.conditions rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.body rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.result rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.integrals rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution] at hc ⊢
  read_rule at hc ⊢
  have c0 := hc
  refine ⟨fun v => I.fn .arccos (env "c" * v), fun v => -(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => -1, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := (ic.arccos_iff _).1 hf
  have hNf : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (env "c" * v) := hN.mono fun v hv => by tauto
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto)) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne_zero hr z0
  have hd := (ic.arccos _ hg z0).comp t hu
  have a1 := V.cos_arccos _ hf
  have a2 := V.sin_arccos _ hf
  have t0 : t ≠ 0 := by tauto
  have k1 : I.cos (I.fn .arccos (env "c" * t)) ≠ 0 := by rw [a1]; exact mul_ne_zero c0 t0
  have k2 := F.tan_of _ k1
  simp only [F.tan_eq, a1, a2]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.heads rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.heads], fun E _ => rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E)
    nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.heads rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.heads], fun E _ => rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
    nonzeroDerivativeMapsAreOpen_complex⟩

/-- If `c = 0`, the written substitution lands at `π / 2`. Its residual
contains an undefined tangent there, independently of the power or source point. -/
theorem rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution_residual_undefined_of_zero_scale_real
    (env : String → ℝ) (x : ℝ) (hc : env "c" = 0) :
    ¬ DefinedWithPowers .real PowerExtension.real
      (Function.update env "x" (substitutedValueAtWithPowers .real PowerExtension.real env
        rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.substs "x" "I1" x))
      (rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.integrals[0]!).2 := by
  simp [rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution, substitutedValueAtWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, hc, Real.arccos_zero, Real.cos_pi_div_two]

/-- The written residual tangent has a value only at a nonzero scale. -/
theorem rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution_condition_range_exact_real :
    rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.ExactConditionRange [] .real := by
  intro E _ env x _ hout c hc
  simp only [rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution, List.mem_singleton] at hc
  subst c
  refine ⟨trivial, trivial, ?_⟩
  simp only [evalWithPowers, Int.cast_zero]
  intro hz
  obtain ⟨_, _, _, h⟩ := hout
  have ht := h ("I1", (rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution.integrals[0]!).2)
    (by simp [rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution])
  simp [rubi05_01_02Rule004PowerOfLinearInArccosOverXSubstitution, CoverageReading.real, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, hz,
    Real.arccos_zero, Real.cos_pi_div_two] at ht

end

end OSR.Rubi
