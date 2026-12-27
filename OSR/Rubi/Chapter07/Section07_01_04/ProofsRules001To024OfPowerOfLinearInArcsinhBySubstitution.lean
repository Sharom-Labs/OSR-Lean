module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: substitution by `arcsinh`

For `s = arcsinh(u)`: `sinh s = u`, `cosh s = √(1 + u²)`, and `s' = u'/√(1 + u²)`, over ℝ and over ℂ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution.conditions rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution.body rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution.result rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution.integrals rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsinh (env "c" * v), fun v => (I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c"),
    fun v => (env "e")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have eY : env "d" + env "e" * t ^ 2 = env "d" * I.root (1 + (env "c" * t) ^ 2) 2 ^ 2 := by
    rw [rs, he]
    ring
  have w0 : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : env "d" ≠ 0 := fun h => w0 (by rw [eY, h, zero_mul])
  have e0 : env "e" ≠ 0 := he ▸ mul_ne_zero (pow_ne_zero 2 c0) d0
  have k1 := L.fn.tanh_of (I.fn .arcsinh (env "c" * t)) (by rw [a2]; exact r0)
  have k2 := L.fn.tanh_eq (I.fn .arcsinh (env "c" * t))
  simp only [k2, eY, a1, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     simp only [he]
     field_simp)

theorem rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution.heads rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution.heads], fun E _ => rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution.heads rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution.heads], fun E _ => rubi07_01_04Rule001XTimesPowerOfLinearInArcsinhOverQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution.conditions rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution.body rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution.result rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution.integrals rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsinh (env "c" * v), fun v => (I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c"),
    fun v => (env "d")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have eY : env "d" + env "e" * t ^ 2 = env "d" * I.root (1 + (env "c" * t) ^ 2) 2 ^ 2 := by
    rw [rs, he]
    ring
  have w0 : ¬t * (env "d" + env "e" * t ^ 2) = 0 := by tauto
  have t0 : t ≠ 0 := left_ne_zero_of_mul w0
  have d0 : env "d" ≠ 0 := fun h => right_ne_zero_of_mul w0 (by rw [eY, h, zero_mul])
  have k3 : ¬I.root (1 + (env "c" * t) ^ 2) 2 * (env "c" * t) = 0 := mul_ne_zero r0 (mul_ne_zero c0 t0)
  simp only [eY, a1, a2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     field_simp)

theorem rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution.heads rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution.heads], fun E _ => rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution.heads rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution.heads], fun E _ => rubi07_01_04Rule003PowerOfLinearInArcsinhOverProductOfXAndQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.conditions rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.body rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.result rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.integrals rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsinh (env "c" * v), fun v => (I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c"),
    fun v => (P.pow (env "c") (env "m" + 1))⁻¹ * (I.root (1 + env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  obtain ⟨hr, z0⟩ := ic.arcsinh_root _ hf
  have r0 := ic.root_ne_zero hr z0
  have rs := ic.root_sq _ hr
  have hd := (ic.arcsinh _ hf).comp t hu
  have a1 := V.sinh_arcsinh _ hf
  have a2 := V.cosh_arcsinh _ hf
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.mul_pow_eq_of_int_or_pos L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have hN0 : I.fnDefined .arcsinh (env "c" * t) := hf
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 := ic.radicand_ne_zero_of_root_ne_zero hy Y1
  have H := IsInverseFunctionWeightAt.arcsinh (a := 1) (b := 0) L ic he hN0 Y0 (by simp)
  have eQ : 1 + env "c" ^ 2 * t ^ 2 = (1 + (env "c" * t) ^ 2) := by ring
  simp only [x3, eQ, a1]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, ((H.hasDerivAt_zero_root_ratio_inv hy).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = s1 at *
     field_simp)

theorem rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.heads rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.heads rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi07_01_04Rule021XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution.heads : List HeadSemantics := []

theorem rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution.conditions rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution.body rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution.result rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution.integrals rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  refine ⟨fun v => env "a" + env "b" * I.fn .arcsinh (env "c" * v), fun v => env "b" * ((I.root (1 + (env "c" * v) ^ 2) 2)⁻¹ * (env "c")),
    fun v => (env "b" * P.pow (env "c") (env "m" + 1))⁻¹ * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.mul_pow_eq_of_int_or_pos L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have Y0 := L.pow.ne_zero _ _ hy
  have H := IsInverseFunctionWeightAt.arcsinh (a := 1) (b := 0) L ic he hf Y0 (by simp)
  have eQ : 1 + env "c" ^ 2 * t ^ 2 = (1 + (env "c" * t) ^ 2) := by ring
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
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | (simp only [mul_eq_zero]; tauto)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = N at *
     generalize P.pow t (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = D at *
     generalize P.pow (1 + (env "c" * t) ^ 2) (env "p") = E1 at *
     generalize I.root (1 + (env "c" * t) ^ 2) 2 = s at *
     field_simp)

theorem rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution.heads rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution.heads], fun E _ => rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)
    (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution.heads rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution.heads], fun E _ => rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)
    (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
