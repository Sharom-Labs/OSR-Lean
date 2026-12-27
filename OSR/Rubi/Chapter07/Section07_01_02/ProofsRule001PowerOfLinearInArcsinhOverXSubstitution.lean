module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_02.StatedRules001To007
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.2: substitution by `arcsinh`

For `s = arcsinh(u)`: `sinh s = u`, `cosh s = √(1 + u²)`, and `s' = u'/√(1 + u²)`, over ℝ and over ℂ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution.heads : List HeadSemantics := []

theorem rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution.conditions rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution.body rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution.result rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution.integrals rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨b0, c0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arcsinh (env "c" * v), fun v => env "b" * ((I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c")),
    fun v => (env "b")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  have hd := ((ic.arcsinh _ hf).comp t hu).const_mul (env "b") |>.const_add (env "a")
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have e0 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) * (env "b")⁻¹ = I.fn .arcsinh (env "c" * t) := by
    field_simp
    ring
  have w0 : ¬t = 0 := by tauto
  have u0 : env "c" * t ≠ 0 := mul_ne_zero c0 w0
  have k1 := L.fn.coth_of _ (by rw [a1]; exact u0)
  have k2 := L.fn.coth_eq (I.fn .arcsinh (env "c" * t))
  simp only [e0, k2, a1, a2]
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (inv_ne_zero r0) c0), hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     field_simp)

theorem rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution.heads rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution.heads], fun E _ => rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution.heads rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution.heads], fun E _ => rubi07_01_02Rule001PowerOfLinearInArcsinhOverXSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
