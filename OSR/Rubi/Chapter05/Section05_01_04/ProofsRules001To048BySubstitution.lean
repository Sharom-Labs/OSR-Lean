module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules001To023WithPowersOfLinearInArccosOrArcsin
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules039To060OfXPowerOverSqrtQuadraticBinomialAndGeneralForms
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: substitution by the inverse sine and cosine

For `s = arcsin(u)`: `sin s = u`, `cos s = √(1 - u²)`, and `s' = u'/√(1 - u²)`, over ℝ and over ℂ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution.conditions rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution.body rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution.result rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution.integrals rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsin (env "c" * v), fun v => (I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => -(env "e")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have eY : env "d" + env "e" * t ^ 2 = env "d" * I.root (1 - (env "c" * t) ^ 2) 2 ^ 2 := by
    rw [ic.root_sq _ hr]
    linear_combination t ^ 2 * he
  have w0 : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : env "d" ≠ 0 := fun h => w0 (by rw [eY, h, zero_mul])
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := by linear_combination he
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have k1 := L.fn.tan_of (I.fn .arcsin (env "c" * t)) (by rw [a2]; exact r0)
  have k2 := L.fn.tan_eq (I.fn .arcsin (env "c" * t))
  simp only [k2, eY, a1, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     simp only [he1]
     field_simp)

theorem rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution.heads rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution.heads rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_04Rule001XTimesPowerOfLinearInArcsinOverQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution.conditions rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution.body rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution.result rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution.integrals rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, c0⟩ := hc
  refine ⟨fun v => I.fn .arccos (env "c" * v), fun v => -(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => (env "e")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have eY : env "d" + env "e" * t ^ 2 = env "d" * I.root (1 - (env "c" * t) ^ 2) 2 ^ 2 := by
    rw [ic.root_sq _ hr]
    linear_combination t ^ 2 * he
  have w0 : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : env "d" ≠ 0 := fun h => w0 (by rw [eY, h, zero_mul])
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := by linear_combination he
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have k1 := L.fn.cot_of (I.fn .arccos (env "c" * t)) (by rw [a2]; exact r0)
  have k2 := L.fn.cot_eq (I.fn .arccos (env "c" * t))
  simp only [k2, eY, a1, a2]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     simp only [he1]
     field_simp)

theorem rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution.heads rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution.heads rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_04Rule002XTimesPowerOfLinearInArccosOverQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution.conditions rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution.body rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution.result rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution.integrals rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, c0⟩ := hc
  refine ⟨fun v => I.fn .arccos (env "c" * v), fun v => -(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => -(env "d")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have eY : env "d" + env "e" * t ^ 2 = env "d" * I.root (1 - (env "c" * t) ^ 2) 2 ^ 2 := by
    rw [ic.root_sq _ hr]
    linear_combination t ^ 2 * he
  have w0 : ¬t * (env "d" + env "e" * t ^ 2) = 0 := by tauto
  have t0 : t ≠ 0 := left_ne_zero_of_mul w0
  have d0 : env "d" ≠ 0 := fun h => right_ne_zero_of_mul w0 (by rw [eY, h, zero_mul])
  have k3 : ¬(env "c" * t) * I.root (1 - (env "c" * t) ^ 2) 2 = 0 := mul_ne_zero (mul_ne_zero c0 t0) r0
  simp only [a1, a2, eY]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution.heads rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution.heads rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_04Rule006PowerOfLinearInArccosOverProductOfXAndQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.conditions rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.body rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.result rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.integrals rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsin (env "c" * v), fun v => (I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c",
    fun v => (P.pow (env "c") (env "m" + 1))⁻¹ * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  obtain ⟨x1, x2, x3⟩ := R.mul_pow_eq_of_int_or_pos L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have eQ : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 - (env "c" * t) ^ 2) := by ring
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 := ic.radicand_ne_zero_of_root_ne_zero hy Y1
  have H := IsInverseFunctionWeightAt.arcsin (a := 1) (b := 0) L ic he hNf Y0 (by simp)
  simp only [x3, eQ, a1]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, ((H.hasDerivAt_zero_root_ratio_inv hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = s1 at *
     field_simp)

theorem rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.heads rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) (.realWithHeads E)
    nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.heads rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_04Rule041XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) (.complexWithHeads E)
    nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.conditions rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.body rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.result rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.integrals rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, c0⟩ := hc
  refine ⟨fun v => I.fn .arccos (env "c" * v), fun v => -(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c",
    fun v => -(P.pow (env "c") (env "m" + 1))⁻¹ * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.mul_pow_eq_of_int_or_pos L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have eQ : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 - (env "c" * t) ^ 2) := by ring
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 := ic.radicand_ne_zero_of_root_ne_zero hy Y1
  have H := IsInverseFunctionWeightAt.arccos (a := 1) (b := 0) L ic he hNf Y0 (by simp)
  simp only [x3, eQ, a1]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0, ((H.hasDerivAt_zero_root_ratio_inv hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = s1 at *
     field_simp)

theorem rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.heads rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) (.realWithHeads E)
    nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.heads rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_04Rule042XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) (.complexWithHeads E)
    nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.conditions rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.body rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.result rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.integrals rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arcsin (env "c" * v), fun v => env "b" * ((I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c"),
    fun v => (env "b" * P.pow (env "c") (env "m" + 1))⁻¹ * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := hf
  have hNf : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (env "c" * v) := hN.mono fun v hv => by tauto
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (by tauto : I.fnDefined .arcsin (env "c" * v))) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne_zero hr z0
  have hd := (ic.arcsin _ hg z0).comp t hu |>.const_mul (env "b") |>.const_add (env "a")
  have a1 := V.sin_arcsin _ hf
  have a2 := V.cos_arcsin _ hf
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.mul_pow_eq_of_int_or_pos L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have eQ : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 - (env "c" * t) ^ 2) := by ring
  have e0 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arcsin (env "c" * t)) * (env "b")⁻¹ = I.fn .arcsin (env "c" * t) := by
    field_simp
    ring
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Y0 := L.pow.ne_zero _ _ hy
  have H := IsInverseFunctionWeightAt.arcsin (a := 1) (b := 0) L ic he hNf Y0 (by simp)
  have hq := H.powDefined_one_add_mul_sq (env "p")
  rw [eQ] at hq
  have E0 := L.alg.ne_zero _ _ hq
  obtain ⟨c1, c2⟩ := R.root_pow_two_mul_add_one L hr z0 (rfl : 2 * env "p" + 1 = _)
  simp only [e0, c2, x3, eQ, a1, a2]
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (inv_ne_zero r0) c0), ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = D at *
     generalize P.pow (1 - (env "c" * t) ^ 2) (env "p") = E1 at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     field_simp)

theorem rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.heads rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.heads], fun E _ => rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) (.realWithHeads E)
    nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.heads rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.heads], fun E _ => rubi05_01_04Rule047XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) (.complexWithHeads E)
    nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.conditions rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.body rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.result rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.integrals rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arccos (env "c" * v), fun v => env "b" * (-(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c"),
    fun v => -(env "b" * P.pow (env "c") (env "m" + 1))⁻¹ * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hg := (ic.arccos_iff _).1 hf
  have hNf : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (env "c" * v) := hN.mono fun v hv => by tauto
  have z0 := ic.arcsin_ne _ _ t (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto)) hu c0
  have hr := ic.arcsin_root _ hg
  have r0 := ic.root_ne_zero hr z0
  have hd := (ic.arccos _ hg z0).comp t hu |>.const_mul (env "b") |>.const_add (env "a")
  have a1 := V.cos_arccos _ hf
  have a2 := V.sin_arccos _ hf
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.mul_pow_eq_of_int_or_pos L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have eQ : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 - (env "c" * t) ^ 2) := by ring
  have e0 : -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arccos (env "c" * t)) * (env "b")⁻¹ = I.fn .arccos (env "c" * t) := by
    field_simp
    ring
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Y0 := L.pow.ne_zero _ _ hy
  have H := IsInverseFunctionWeightAt.arccos (a := 1) (b := 0) L ic he hNf Y0 (by simp)
  have hq := H.powDefined_one_add_mul_sq (env "p")
  rw [eQ] at hq
  have E0 := L.alg.ne_zero _ _ hq
  obtain ⟨c1, c2⟩ := R.root_pow_two_mul_add_one L hr z0 (rfl : 2 * env "p" + 1 = _)
  simp only [e0, c2, x3, eQ, a1, a2]
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0), ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = D at *
     generalize P.pow (1 - (env "c" * t) ^ 2) (env "p") = E1 at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     field_simp)

theorem rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.heads rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.heads], fun E _ => rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) (.realWithHeads E)
    nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.heads rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.heads], fun E _ => rubi05_01_04Rule048XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) (.complexWithHeads E)
    nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
