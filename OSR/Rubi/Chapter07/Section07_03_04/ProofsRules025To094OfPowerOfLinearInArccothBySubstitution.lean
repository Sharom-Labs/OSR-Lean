module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules013To029WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules030To044WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules083To096WithPowersOfLinearInArccothOrArctanh
public import OSR.Toolkit.ArctanhValues
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.PowersOfSquares
import OSR.Toolkit.ReciprocalQuadratic

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: substitution by the inverse hyperbolic tangent, without a power of `x`

`y = arctanh(c x)` or `y = arctanh(1/(c x))` is the new variable. Wherever it has a value, `1 - (c x)²` or `1 - 1/(c x)²` is off the
branch cut of the square root, so the rules hold over ℂ without leaving out points. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : ArctanhValues I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01.conditions rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01.body rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01.result rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01.integrals rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he', d0, c0⟩ := hc
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  refine ⟨fun v => I.fn .arctanh (env "c" * v), fun v => (1 + -(env "c" * v) ^ 2)⁻¹ * env "c", fun _ => 1 * (env "c" * I.root (env "d") 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arctanh (env "c" * t) := by tauto
  have h1 : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hu := h1
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne_zero hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctanh _ hf).comp t hu
  have a1 := V.sinh _ hf
  have a2 := V.cosh _ hf
  set s := I.root (1 + -(env "c" * t) ^ 2) 2 with hs0
  have eU : env "d" + env "e" * t ^ 2 = env "d" * s ^ 2 := by
    rw [s2, he]
    ring
  have w0 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 ∧ ¬I.root (env "d" + env "e" * t ^ 2) 2 = 0 := by tauto
  have hz : SquareRootDefinedAndNonzero I (1 + -(env "c" * t) ^ 2) := ⟨hr, r1⟩
  have hrs : ∀ {z}, SquareRootDefinedAndNonzero I z → I.rootDefined (env "d") 2 ∧ I.root (env "d") 2 ≠ 0 ∧
      I.root (env "d" * z) 2 = I.root (env "d") 2 * I.root z 2 := fun {z} hz => by
    have d5 : env "d" ≠ 0 := fun h => by
      have h2 : P.powDefined (env "d" + env "e" * t ^ 2) 2⁻¹ := L.root_pow _ _ w0.1 (L.ne_zero_of_root_ne_zero w0.1 w0.2)
      exact L.pow.ne_zero _ _ h2 (by rw [he, h]; ring)
    obtain ⟨p1, p2, p3⟩ := L.pow_scale hs (u := z) (p := 2⁻¹) d5 (.inr d0) (L.root_pow _ _ hz.1 hz.2)
    have r2 := L.root_of_half _ _ 1 p1 (by norm_num)
    refine ⟨r2, L.root_ne_zero r2 d5, ?_⟩
    rw [L.pow_half _ (mul_ne_zero d5 hz.2), L.pow_half _ d5, L.pow_half _ hz.2] at p3
    exact p3
  obtain ⟨d1, d2, d3⟩ := hrs hz
  have k1 := L.fn.sech_of (I.fn .arctanh (env "c" * t)) (by rw [a2]; exact inv_ne_zero r0)
  have k2 := L.fn.sech_eq (I.fn .arctanh (env "c" * t))
  rw [a2, inv_inv] at k2
  have eR : I.root (env "d" + env "e" * t ^ 2) 2 = I.root (env "d") 2 * s := by
    rw [show env "d" + env "e" * t ^ 2 = env "d" * (1 + -(env "c" * t) ^ 2) by rw [he]; ring, d3]
  simp only [k2, eR]
  have d4 : ¬I.root (env "d") 2 = 0 := d2
  have d5 : ¬env "c" * I.root (env "d") 2 = 0 := mul_ne_zero c0 d2
  refine ⟨hd, mul_ne_zero (inv_ne_zero r1) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | tauto
  | (rw [← s2]
     field_simp
     try ring)

theorem rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01.heads rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real⟩

theorem rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01.heads rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex⟩

theorem rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : ArctanhValues I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution.conditions rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution.body rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution.result rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution.integrals rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he', d0, c0⟩ := hc
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  refine ⟨fun v => I.fn .arctanh (env "c" * v), fun v => (1 + -(env "c" * v) ^ 2)⁻¹ * env "c", fun _ => 1 * (env "c" * I.root (env "d") 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arctanh (env "c" * t) := by tauto
  have h1 : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hu := h1
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne_zero hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctanh _ hf).comp t hu
  have a1 := V.sinh _ hf
  have a2 := V.cosh _ hf
  set s := I.root (1 + -(env "c" * t) ^ 2) 2 with hs0
  have eU : env "d" + env "e" * t ^ 2 = env "d" * s ^ 2 := by
    rw [s2, he]
    ring
  have w0 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 ∧ ¬I.root (env "d" + env "e" * t ^ 2) 2 = 0 := by tauto
  have hz : SquareRootDefinedAndNonzero I (1 + -(env "c" * t) ^ 2) := ⟨hr, r1⟩
  have hrs : ∀ {z}, SquareRootDefinedAndNonzero I z → I.rootDefined (env "d") 2 ∧ I.root (env "d") 2 ≠ 0 ∧
      I.root (env "d" * z) 2 = I.root (env "d") 2 * I.root z 2 := fun {z} hz => by
    have d5 : env "d" ≠ 0 := fun h => by
      have h2 : P.powDefined (env "d" + env "e" * t ^ 2) 2⁻¹ := L.root_pow _ _ w0.1 (L.ne_zero_of_root_ne_zero w0.1 w0.2)
      exact L.pow.ne_zero _ _ h2 (by rw [he, h]; ring)
    obtain ⟨p1, p2, p3⟩ := L.pow_scale hs (u := z) (p := 2⁻¹) d5 (.inr d0) (L.root_pow _ _ hz.1 hz.2)
    have r2 := L.root_of_half _ _ 1 p1 (by norm_num)
    refine ⟨r2, L.root_ne_zero r2 d5, ?_⟩
    rw [L.pow_half _ (mul_ne_zero d5 hz.2), L.pow_half _ d5, L.pow_half _ hz.2] at p3
    exact p3
  obtain ⟨d1, d2, d3⟩ := hrs hz
  have k1 := L.fn.sech_of (I.fn .arctanh (env "c" * t)) (by rw [a2]; exact inv_ne_zero r0)
  have k2 := L.fn.sech_eq (I.fn .arctanh (env "c" * t))
  rw [a2, inv_inv] at k2
  have eR : I.root (env "d" + env "e" * t ^ 2) 2 = I.root (env "d") 2 * s := by
    rw [show env "d" + env "e" * t ^ 2 = env "d" * (1 + -(env "c" * t) ^ 2) by rw [he]; ring, d3]
  simp only [k2, eR]
  have d4 : ¬I.root (env "d") 2 = 0 := d2
  have d5 : ¬env "c" * I.root (env "d") 2 = 0 := mul_ne_zero c0 d2
  refine ⟨hd, mul_ne_zero (inv_ne_zero r1) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | tauto
  | (rw [← s2]
     field_simp
     try ring)

theorem rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution.heads rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real⟩

theorem rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution.heads rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex⟩

theorem rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : ArctanhValues I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution.conditions rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution.body rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution.result rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution.integrals rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hc
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hc
  refine ⟨fun v => I.fn .arctanh ((env "c" * v)⁻¹), fun v => (1 + -((env "c" * v)⁻¹) ^ 2)⁻¹ * (-(env "c") / (env "c" * v) ^ 2), fun v => -1 * v * I.root (1 + -1 * 1 * (env "c" ^ 2 * v ^ 2)⁻¹) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arctanh ((env "c" * t)⁻¹) := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have h1 : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hu : HasDerivAt (fun v => (env "c" * v)⁻¹) (-(env "c") / (env "c" * t) ^ 2) t := h1.fun_inv u0
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne_zero hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctanh _ hf).comp t hu
  have a1 := V.sinh _ hf
  have a2 := V.cosh _ hf
  set s := I.root (1 + -((env "c" * t)⁻¹) ^ 2) 2 with hs0
  have eU : env "d" + env "e" * t ^ 2 = -1 * env "d" * ((env "c" * t) ^ 2 * s ^ 2) := by
    rw [s2, he]
    field_simp
    ring
  have w0 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 ∧ ¬I.root (env "d" + env "e" * t ^ 2) 2 = 0 := by tauto
  have rU : SquareRootDefinedAndNonzero I (env "d" + env "e" * t ^ 2) := ⟨w0.1, L.ne_zero_of_root_ne_zero w0.1 w0.2⟩
  have rU3 := rU.1
  have rU1 := L.root_ne_zero rU.1 rU.2
  have rU2 := L.root_sq _ rU.1
  have D0 : env "d" ≠ 0 := fun h => rU.2 (by rw [eU, h, mul_zero, zero_mul])
  have eS : (env "c" ^ 2 * t ^ 2 + -1 * 1) * (env "c" ^ 2 * t ^ 2)⁻¹ = 1 + -((env "c" * t)⁻¹) ^ 2 := by
    field_simp
  have qt : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  have hφ := (L.hasDerivAt_mul_sqrt_reciprocal_ratio_zero c0 t0 (by rw [eS]; exact ⟨hr, r1⟩) rU he).const_mul (-1)
  have k1 := L.fn.csch_of (I.fn .arctanh (env "c" * t)⁻¹) (by rw [a1]; exact mul_ne_zero (inv_ne_zero u0) (inv_ne_zero r0))
  have k2 := L.fn.csch_eq (I.fn .arctanh (env "c" * t)⁻¹)
  rw [a1] at k2
  have eS1 : 1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹ = 1 + -((env "c" * t)⁻¹) ^ 2 := by
    field_simp
  replace hφ : HasDerivAt (fun v => -1 * v * I.root (1 + -1 * 1 * (env "c" ^ 2 * v ^ 2)⁻¹) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) 0 t := by
    refine (hφ.congr_deriv (mul_zero _)).congr_of_eventuallyEq ((continuousAt_id.eventually_ne t0).mono fun v hv => ?_)
    have hv : v ≠ 0 := hv
    have e2 : 1 + -1 * 1 * (env "c" ^ 2 * v ^ 2)⁻¹ = (env "c" ^ 2 * v ^ 2 + -1 * 1) * (env "c" ^ 2 * v ^ 2)⁻¹ := by
      field_simp
    beta_reduce
    rw [e2]
    ring
  have hr3 : I.rootDefined (1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹) 2 := by rw [eS1]; exact hr
  simp only [k2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r1) (div_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero 2 u0)), hφ, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | tauto
  | (rw [← s2]
     rw [eS1, ← hs0]
     field_simp
     try ring)

theorem rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution.heads rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution.heads rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi07_03_04Rule026PowerOfLinearInArccothOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : ArctanhValues I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution.conditions rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution.body rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution.result rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution.integrals rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hc
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hc
  refine ⟨fun v => I.fn .arctanh ((env "c" * v)⁻¹), fun v => (1 + -((env "c" * v)⁻¹) ^ 2)⁻¹ * (-(env "c") / (env "c" * v) ^ 2), fun v => -1 * env "c" * v * I.root (1 + -1 * 1 * (env "c" ^ 2 * v ^ 2)⁻¹) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arctanh ((env "c" * t)⁻¹) := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have h1 : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hu : HasDerivAt (fun v => (env "c" * v)⁻¹) (-(env "c") / (env "c" * t) ^ 2) t := h1.fun_inv u0
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne_zero hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctanh _ hf).comp t hu
  have a1 := V.sinh _ hf
  have a2 := V.cosh _ hf
  set s := I.root (1 + -((env "c" * t)⁻¹) ^ 2) 2 with hs0
  have eU : env "d" + env "e" * t ^ 2 = -1 * env "d" * ((env "c" * t) ^ 2 * s ^ 2) := by
    rw [s2, he]
    field_simp
    ring
  have w0 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 ∧ ¬t * I.root (env "d" + env "e" * t ^ 2) 2 = 0 := by tauto
  have rU : SquareRootDefinedAndNonzero I (env "d" + env "e" * t ^ 2) := ⟨w0.1, L.ne_zero_of_root_ne_zero w0.1 (right_ne_zero_of_mul w0.2)⟩
  have rU3 := rU.1
  have rU1 := L.root_ne_zero rU.1 rU.2
  have rU2 := L.root_sq _ rU.1
  have D0 : env "d" ≠ 0 := fun h => rU.2 (by rw [eU, h, mul_zero, zero_mul])
  have eS : (env "c" ^ 2 * t ^ 2 + -1 * 1) * (env "c" ^ 2 * t ^ 2)⁻¹ = 1 + -((env "c" * t)⁻¹) ^ 2 := by
    field_simp
  have qt : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  have hφ := (L.hasDerivAt_mul_sqrt_reciprocal_ratio_zero c0 t0 (by rw [eS]; exact ⟨hr, r1⟩) rU he).const_mul (-1 * env "c")
  have k1 := L.fn.sech_of (I.fn .arctanh (env "c" * t)⁻¹) (by rw [a2]; exact inv_ne_zero r0)
  have k2 := L.fn.sech_eq (I.fn .arctanh (env "c" * t)⁻¹)
  rw [a2, inv_inv] at k2
  have eS1 : 1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹ = 1 + -((env "c" * t)⁻¹) ^ 2 := by
    field_simp
  replace hφ : HasDerivAt (fun v => -1 * env "c" * v * I.root (1 + -1 * 1 * (env "c" ^ 2 * v ^ 2)⁻¹) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) 0 t := by
    refine (hφ.congr_deriv (mul_zero _)).congr_of_eventuallyEq ((continuousAt_id.eventually_ne t0).mono fun v hv => ?_)
    have hv : v ≠ 0 := hv
    have e2 : 1 + -1 * 1 * (env "c" ^ 2 * v ^ 2)⁻¹ = (env "c" ^ 2 * v ^ 2 + -1 * 1) * (env "c" ^ 2 * v ^ 2)⁻¹ := by
      field_simp
    beta_reduce
    rw [e2]
    ring
  have hr3 : I.rootDefined (1 + -1 * 1 * (env "c" ^ 2 * t ^ 2)⁻¹) 2 := by rw [eS1]; exact hr
  simp only [k2]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r1) (div_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero 2 u0)), hφ, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | tauto
  | (rw [← s2]
     rw [eS1, ← hs0]
     field_simp
     try ring)

theorem rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution.heads rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution.heads rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi07_03_04Rule094PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : ArctanhValues I) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hs : ∀ d u p, I.lt 0 d → P.powDefined u p → P.powDefined (d * u) p) (H : InverseRootPowerLaw I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution.conditions rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution.body rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution.result rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution.integrals rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he', hq, c0⟩ := hc
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  refine ⟨fun v => I.fn .arctanh (env "c" * v), fun v => (1 + -(env "c" * v) ^ 2)⁻¹ * env "c", fun _ => P.pow (env "d") (env "q") * (env "c")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arctanh (env "c" * t) := by tauto
  have h1 : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hu := h1
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne_zero hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctanh _ hf).comp t hu
  have a1 := V.sinh _ hf
  have a2 := V.cosh _ hf
  set s := I.root (1 + -(env "c" * t) ^ 2) 2 with hs0
  have eU : env "d" + env "e" * t ^ 2 = env "d" * s ^ 2 := by
    rw [s2, he]
    ring
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "q") := by tauto
  have U0 := L.pow.ne_zero _ _ hU
  have D0 : env "d" ≠ 0 := fun h => U0 (by rw [eU, h, zero_mul])
  obtain ⟨z1, -, -⟩ := H _ (env "q") ⟨hr, r1⟩
  obtain ⟨-, z2, z3⟩ := H _ (env "q" + 1) ⟨hr, r1⟩
  rw [← hs0] at z2 z3
  obtain ⟨d1, d2, d3⟩ := L.pow_scale hs D0 hq z1
  have pU : P.pow (env "d" + env "e" * t ^ 2) (env "q") = P.pow (env "d") (env "q") * P.pow (1 + -(env "c" * t) ^ 2) (env "q") := by
    rw [← d3, eU, s2]
  rw [L.pow_add_one r1] at z3
  have Z0 := L.alg.ne_zero _ _ z1
  have y1 := L.alg.ne_zero _ _ z2
  simp only [a2, pU, z3] at y1 ⊢
  generalize P.pow (1 + -(env "c" * t) ^ 2) (env "q") = Z at *
  refine ⟨hd, mul_ne_zero (inv_ne_zero r1) c0, by simpa using hasDerivAt_const t (P.pow (env "d") (env "q") * (env "c")⁻¹), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | tauto
  | (rw [← s2]
     field_simp
     try ring)

theorem rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution.heads rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution.heads], fun E _ => rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real pow_defined_scale_real (.realWithHeads E)⟩

theorem rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution.heads rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution.heads], fun E _ => rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex pow_defined_scale_complex (.complexWithHeads E)⟩

theorem rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : ArctanhValues I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.conditions rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.body rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.result rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.integrals rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he', ⟨j, hj⟩⟩ := hc
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  refine ⟨fun v => I.fn .arctanh ((env "c" * v)⁻¹), fun v => (1 + -((env "c" * v)⁻¹) ^ 2)⁻¹ * (-(env "c") / (env "c" * v) ^ 2), fun _ => -1 * P.pow (-1 * env "d") (env "q") * (env "c")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  set s := I.root (1 + -((env "c" * t)⁻¹) ^ 2) 2 with hs0
  have eU : env "d" + env "e" * t ^ 2 = -1 * env "d" * ((env "c" * t) ^ 2 * s ^ 2) := by
    rw [s2, he]
    field_simp
    ring
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "q") := by tauto
  have U0 := L.pow.ne_zero _ _ hU
  have D0 : env "d" ≠ 0 := fun h => U0 (by rw [eU, h, mul_zero, zero_mul])
  have M0 : -1 * env "d" ≠ 0 := mul_ne_zero (neg_ne_zero.2 one_ne_zero) D0
  have pU : P.pow (env "d" + env "e" * t ^ 2) (env "q") = P.pow (-1 * env "d") (env "q") * (((env "c") ^ j * t ^ j) ^ 2 * (s ^ j) ^ 2) := by
    rw [hj, L.pow.pow_int, L.pow.pow_int, eU, mul_zpow, mul_sq_mul_sq_zpow]
  have eN : 2 * (env "q" + 1) = ((0 + 2 * j + 2 : ℤ) : 𝕜) := by
    rw [hj]
    push_cast
    ring
  have D1 : P.pow (-1 * env "d") (env "q") ≠ 0 := L.alg.ne_zero _ _ (hj ▸ L.pow.int_defined _ _ M0)
  have dD : P.powDefined (-1 * env "d") (env "q") := hj ▸ L.pow.int_defined _ _ M0
  have zN : ∀ z : 𝕜, z ≠ 0 → z ^ (0 + 2 * j + 2) = z ^ (0 : ℤ) * (z ^ j) ^ 2 * z ^ 2 := fun z z0 =>
    zpow_add_two_mul_add z0 0 j 2
  have dS : P.powDefined ((env "c" * t)⁻¹ * s⁻¹) (2 * (env "q" + 1)) := eN ▸ L.pow.int_defined _ _ (mul_ne_zero (inv_ne_zero u0) (inv_ne_zero r0))
  have pS : P.pow ((env "c" * t)⁻¹ * s⁻¹) (2 * (env "q" + 1)) = (((env "c") ^ j * t ^ j) ^ 2 * (env "c" * t) ^ 2 *
      ((s ^ j) ^ 2 * s ^ 2))⁻¹ := by
    rw [eN, L.pow.pow_int, ← mul_inv, inv_zpow, zN _ (mul_ne_zero u0 r0)]
    simp only [mul_zpow, mul_pow, zpow_zero]
    ring
  have y1 := L.alg.ne_zero _ _ dS
  simp only [a1, pU, pS] at y1 ⊢
  refine ⟨hd, mul_ne_zero (inv_ne_zero r1) (div_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero 2 u0)), hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | (rw [← s2]
     generalize P.pow (-1 * env "d") (env "q") = X at *
     have J1 : (env "c") ^ j ≠ 0 := zpow_ne_zero _ c0
     have J2 : t ^ j ≠ 0 := zpow_ne_zero _ t0
     have J3 : s ^ j ≠ 0 := zpow_ne_zero _ r0
     generalize s ^ j = Z4 at *
     generalize (env "c") ^ j = Z5 at *
     generalize t ^ j = Z6 at *
     field_simp
     try ring)
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | tauto

theorem rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.heads rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.heads], fun E _ => rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.heads rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.heads], fun E _ => rubi07_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

theorem rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : ArctanhValues I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.conditions rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.body rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.result rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.integrals rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he', ⟨j, hj⟩⟩ := hc
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  refine ⟨fun v => I.fn .arctanh ((env "c" * v)⁻¹), fun v => (1 + -((env "c" * v)⁻¹) ^ 2)⁻¹ * (-(env "c") / (env "c" * v) ^ 2), fun v => -1 * P.pow (-1 * env "d") (env "q" + 1 * 2⁻¹) * v * I.root ((env "c" ^ 2 * v ^ 2 + -1 * 1) * (env "c" ^ 2 * v ^ 2)⁻¹) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  set s := I.root (1 + -((env "c" * t)⁻¹) ^ 2) 2 with hs0
  have eU : env "d" + env "e" * t ^ 2 = -1 * env "d" * ((env "c" * t) ^ 2 * s ^ 2) := by
    rw [s2, he]
    field_simp
    ring
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "q") := by tauto
  have U0 := L.pow.ne_zero _ _ hU
  have D0 : env "d" ≠ 0 := fun h => U0 (by rw [eU, h, mul_zero, zero_mul])
  have M0 : -1 * env "d" ≠ 0 := mul_ne_zero (neg_ne_zero.2 one_ne_zero) D0
  have hq2 : env "q" = ((j - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hj - h2
  have rU : SquareRootDefinedAndNonzero I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ j hU (by linear_combination hj), U0⟩
  have rU3 := rU.1
  have rU1 := L.root_ne_zero rU.1 U0
  have rU2 := L.root_sq _ rU.1
  have pU : P.pow (env "d" + env "e" * t ^ 2) (env "q") = (-1 * env "d") ^ (j - 1) * (((env "c") ^ (j - 1) * t ^ (j - 1)) ^ 2 * (s ^ (j - 1)) ^ 2) * I.root (env "d" + env "e" * t ^ 2) 2 := by
    rw [(L.pow_int_half hq2 rU).2.2, eU, mul_zpow, mul_sq_mul_sq_zpow]
  have eN : 2 * (env "q" + 1) = ((0 + 2 * (j - 1) + 3 : ℤ) : 𝕜) := by
    push_cast at hq2 ⊢
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hq2 + h2
  have zN : ∀ z : 𝕜, z ≠ 0 → z ^ (0 + 2 * (j - 1) + 3) = z ^ (0 : ℤ) * (z ^ (j - 1)) ^ 2 * z ^ 3 := fun z z0 =>
    zpow_add_two_mul_add z0 0 (j - 1) 3
  have dS : P.powDefined ((env "c" * t)⁻¹ * s⁻¹) (2 * (env "q" + 1)) := eN ▸ L.pow.int_defined _ _ (mul_ne_zero (inv_ne_zero u0) (inv_ne_zero r0))
  have pS : P.pow ((env "c" * t)⁻¹ * s⁻¹) (2 * (env "q" + 1)) = (((env "c") ^ (j - 1) * t ^ (j - 1)) ^ 2 * (env "c" * t) ^ 3 *
      ((s ^ (j - 1)) ^ 2 * s ^ 3))⁻¹ := by
    rw [eN, L.pow.pow_int, ← mul_inv, inv_zpow, zN _ (mul_ne_zero u0 r0)]
    simp only [mul_zpow, mul_pow, zpow_zero]
    ring
  have y1 := L.alg.ne_zero _ _ dS
  have eS : (env "c" ^ 2 * t ^ 2 + -1 * 1) * (env "c" ^ 2 * t ^ 2)⁻¹ = 1 + -((env "c" * t)⁻¹) ^ 2 := by
    field_simp
  have pd : P.pow (-1 * env "d") (env "q" + 1 * 2⁻¹) = (-1 * env "d") ^ (j - 1) * (-1 * env "d") := by
    rw [show env "q" + 1 * 2⁻¹ = ((j : ℤ) : 𝕜) by linear_combination hj, L.pow.pow_int, ← zpow_add_one₀ M0, sub_add_cancel]
  have dd : P.powDefined (-1 * env "d") (env "q" + 1 * 2⁻¹) := by
    rw [show env "q" + 1 * 2⁻¹ = ((j : ℤ) : 𝕜) by linear_combination hj]
    exact L.pow.int_defined _ _ M0
  have qt : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  have hφ := (L.hasDerivAt_mul_sqrt_reciprocal_ratio_zero c0 t0 (by rw [eS]; exact ⟨hr, r1⟩) rU he).const_mul (-1 * P.pow (-1 * env "d") (env "q" + 1 * 2⁻¹))
  replace hφ : HasDerivAt (fun v => -1 * P.pow (-1 * env "d") (env "q" + 1 * 2⁻¹) * v * I.root ((env "c" ^ 2 * v ^ 2 + -1 * 1) * (env "c" ^ 2 * v ^ 2)⁻¹) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) 0 t := (hφ.congr_deriv (mul_zero _)).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [mul_inv]
    ring)
  have hr2 := (by rw [eS]; exact ⟨hr, r1⟩ : SquareRootDefinedAndNonzero I ((env "c" ^ 2 * t ^ 2 + -1 * 1) * (env "c" ^ 2 * t ^ 2)⁻¹))
  have hr3 := hr2.1
  simp only [a1, pU, pS] at y1 ⊢
  refine ⟨hd, mul_ne_zero (inv_ne_zero r1) (div_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero 2 u0)), hφ, ?_⟩
  repeat' apply And.intro
  all_goals first
  | (rw [← s2]
     rw [eS, ← hs0, pd]
     have x1 : I.root (env "d" + env "e" * t ^ 2) 2 ^ 2 = -1 * env "d" * ((env "c" * t) ^ 2 * s ^ 2) := rU2.trans eU
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = r at *
     have J1 : (env "c") ^ (j - 1) ≠ 0 := zpow_ne_zero _ c0
     have J2 : t ^ (j - 1) ≠ 0 := zpow_ne_zero _ t0
     have J3 : s ^ (j - 1) ≠ 0 := zpow_ne_zero _ r0
     field_simp
     rw [x1]
     ring)
  | assumption
  | exact L.fn.sinh_def _
  | exact L.fn.cosh_def _
  | tauto

theorem rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.heads rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.heads], fun E _ => rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.heads rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution.heads], fun E _ => rubi07_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccothSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end OSR.Rubi
