module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.3: substitution by the inverse sine and cosine

For `s = arcsin(u)`: `sin s = u`, `cos s = √(1 - u²)`, and `s' = u'/√(1 - u²)`, over ℝ and over ℂ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution.conditions rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution.body rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution.result rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution.integrals rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsin (env "c" * v), fun v => (I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => (env "c" * env "d")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have k1 := L.fn.sec_of (I.fn .arcsin (env "c" * t)) (by rw [a2]; exact r0)
  have k2 := L.fn.sec_eq (I.fn .arcsin (env "c" * t))
  simp only [k2, eY, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution.heads rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution.heads rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_03Rule017PowerOfLinearInArcsinOverQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution.conditions rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution.body rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution.result rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution.integrals rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, c0⟩ := hc
  refine ⟨fun v => I.fn .arccos (env "c" * v), fun v => -(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c", fun _ => -(env "c" * env "d")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have k1 := L.fn.csc_of (I.fn .arccos (env "c" * t)) (by rw [a2]; exact r0)
  have k2 := L.fn.csc_eq (I.fn .arccos (env "c" * t))
  simp only [k2, eY, a2]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize I.root _ 2 = s at *
     field_simp)

theorem rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution.heads rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution.heads rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_03Rule018PowerOfLinearInArccosOverQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.conditions rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.body rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.result rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.integrals rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, b0, c0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arcsin (env "c" * v), fun v => env "b" * ((I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c"),
    fun v => (env "b" * env "c")⁻¹ * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  simp only [e0, c2, eQ, a2]
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (inv_ne_zero r0) c0), ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = D at *
     generalize P.pow (1 - (env "c" * t) ^ 2) (env "p") = E1 at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     field_simp)

theorem rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.heads rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.heads], fun E _ => rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) (.realWithHeads E)
    nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.heads rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution.heads], fun E _ => rubi05_01_03Rule023QuadraticBinomialPowerTimesPowerOfLinearInArcsinSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) (.complexWithHeads E)
    nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.conditions rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.body rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.result rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.integrals rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, b0, c0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arccos (env "c" * v), fun v => env "b" * (-(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c"),
    fun v => -(env "b" * env "c")⁻¹ * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  simp only [e0, c2, eQ, a2]
  refine ⟨hd, mul_ne_zero b0 (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0), ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = D at *
     generalize P.pow (1 - (env "c" * t) ^ 2) (env "p") = E1 at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     field_simp)

theorem rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.heads rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.heads], fun E _ => rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) (.realWithHeads E)
    nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.heads rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution.heads], fun E _ => rubi05_01_03Rule024QuadraticBinomialPowerTimesPowerOfLinearInArccosSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) (.complexWithHeads E)
    nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
