module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
public import OSR.Toolkit.ReductionScale
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: half-integer powers of `d + e x²`, and substitution by the inverse sine and cosine -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 5.1.5 #17: a square root taken out of the power. -/
theorem rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.conditions rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.body rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.result rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, ite_true]
  read_rule
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have hD : P.powDefined (d + e * x ^ 2) p := by tauto
  have hr := H _ _ hD hc
  have h0 := L.pow.ne_zero _ _ hD
  have hn := L.root_ne_zero hr h0
  obtain ⟨a1, a2⟩ := L.alg.add _ p (-(2⁻¹)) hD (L.root_pow _ (-(2⁻¹)) hr h0)
  have hs := L.pow_half _ h0
  have hi : P.pow (d + e * x ^ 2) (-(2⁻¹)) = (I.root (d + e * x ^ 2) 2)⁻¹ := by
    rw [← hs]
    simpa using (L.alg.mul_int _ 2⁻¹ (-1) (L.root_pow _ 2⁻¹ hr h0)).2
  simp only [neg_mul, one_mul, mul_one, a2, hi]
  refine ⟨by tauto, ?_⟩
  generalize I.root (d + e * x ^ 2) 2 = r at *
  field_simp

theorem rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real : rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .real := rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws InterpretationLaws.real root_defined_of_pow_defined_of_not_int_real

theorem rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_complex : rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_01_05Rule029LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws InterpretationLaws.complex root_defined_of_pow_defined_of_not_int_complex

/-- 5.1.5 #18: a square root taken out of the power. -/
theorem rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.conditions rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.body rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.result rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, ite_true]
  read_rule
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have hD : P.powDefined (d + e * x ^ 2) p := by tauto
  have hr := H _ _ hD hc
  have h0 := L.pow.ne_zero _ _ hD
  have hn := L.root_ne_zero hr h0
  obtain ⟨a1, a2⟩ := L.alg.add _ p (-(2⁻¹)) hD (L.root_pow _ (-(2⁻¹)) hr h0)
  have hs := L.pow_half _ h0
  have hi : P.pow (d + e * x ^ 2) (-(2⁻¹)) = (I.root (d + e * x ^ 2) 2)⁻¹ := by
    rw [← hs]
    simpa using (L.alg.mul_int _ 2⁻¹ (-1) (L.root_pow _ 2⁻¹ hr h0)).2
  simp only [neg_mul, one_mul, mul_one, a2, hi]
  refine ⟨by tauto, ?_⟩
  generalize I.root (d + e * x ^ 2) 2 = r at *
  field_simp

theorem rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_real : rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .real := rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws InterpretationLaws.real root_defined_of_pow_defined_of_not_int_real

theorem rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_complex : rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_01_05Rule030LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws InterpretationLaws.complex root_defined_of_pow_defined_of_not_int_complex

/-- 5.1.5 #25: a square root taken out of the power. -/
theorem rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.conditions rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.body rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.result rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, ite_true]
  read_rule
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have hD : P.powDefined (d + e * x ^ 2) p := by tauto
  have hr := H _ _ hD hc
  have h0 := L.pow.ne_zero _ _ hD
  have hn := L.root_ne_zero hr h0
  obtain ⟨a1, a2⟩ := L.alg.add _ p 2⁻¹ hD (L.root_pow _ 2⁻¹ hr h0)
  rw [one_mul, a2, L.pow_half _ h0]
  refine ⟨by tauto, ?_⟩
  generalize I.root (d + e * x ^ 2) 2 = r at *
  field_simp

theorem rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real : rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .real := rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws InterpretationLaws.real root_defined_of_pow_defined_of_not_int_real

theorem rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_complex : rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_01_05Rule037LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws InterpretationLaws.complex root_defined_of_pow_defined_of_not_int_complex

/-- 5.1.5 #26: a square root taken out of the power. -/
theorem rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.conditions rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.body rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.result rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, ite_true]
  read_rule
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have hD : P.powDefined (d + e * x ^ 2) p := by tauto
  have hr := H _ _ hD hc
  have h0 := L.pow.ne_zero _ _ hD
  have hn := L.root_ne_zero hr h0
  obtain ⟨a1, a2⟩ := L.alg.add _ p 2⁻¹ hD (L.root_pow _ 2⁻¹ hr h0)
  rw [one_mul, a2, L.pow_half _ h0]
  refine ⟨by tauto, ?_⟩
  generalize I.root (d + e * x ^ 2) 2 = r at *
  field_simp

theorem rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_real : rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .real := rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws InterpretationLaws.real root_defined_of_pow_defined_of_not_int_real

theorem rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_complex : rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_01_05Rule038LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws InterpretationLaws.complex root_defined_of_pow_defined_of_not_int_complex

noncomputable def rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P) (Sc : PositiveScaleLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.conditions rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.body rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.result rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.integrals rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, dp, c0⟩ := hc
  refine ⟨fun v => I.fn .arcsin (env "c" * v), fun v => (I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c",
    fun _ => 1 * (P.pow (env "c") (env "m" + 1) * I.root (env "d") 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have hx : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.mul_pow_eq_of_int_or_pos L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have eS : env "c" * env "f" + env "g" * (env "c" * t) = env "c" * (env "f" + env "g" * t) := by ring
  obtain ⟨d1, d2⟩ := L.root_of_pos _ dp
  have eQ : env "d" + env "e" * t ^ 2 = env "d" * (1 - (env "c" * t) ^ 2) := by linear_combination t ^ 2 * he
  have eR := Sc.root _ _ dp hr
  simp only [a1, eS, x3, eQ, eR]
  refine ⟨hd, mul_ne_zero (inv_ne_zero r0) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact mul_ne_zero x4 (L.root_ne_zero d1 d2)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     generalize I.root (env "d") 2 = s1 at *
     field_simp)

theorem rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.heads rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) (.realWithHeads E) (.realWithHeads E)
    nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.heads rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_05Rule035LinearPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) (.complexWithHeads E) (.complexWithHeads E)
    nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.heads : List HeadSemantics := []

theorem rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) (R : PowersOfRoots I P) (Sc : PositiveScaleLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.conditions rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.body rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.result rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.integrals rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hm, dp, c0⟩ := hc
  refine ⟨fun v => I.fn .arccos (env "c" * v), fun v => -(I.root (1 - (env "c" * v) ^ 2) 2)⁻¹ * env "c",
    fun _ => -1 * (P.pow (env "c") (env "m" + 1) * I.root (env "d") 2)⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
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
  have hx : P.powDefined (env "f" + env "g" * t) (env "m") := by tauto
  obtain ⟨x1, x2, x3⟩ := R.mul_pow_eq_of_int_or_pos L hm c0 hx (rfl : env "m" + 1 = _)
  have x4 := L.alg.ne_zero _ _ x2
  have eS : env "c" * env "f" + env "g" * (env "c" * t) = env "c" * (env "f" + env "g" * t) := by ring
  obtain ⟨d1, d2⟩ := L.root_of_pos _ dp
  have eQ : env "d" + env "e" * t ^ 2 = env "d" * (1 - (env "c" * t) ^ 2) := by linear_combination t ^ 2 * he
  have eR := Sc.root _ _ dp hr
  simp only [a1, eS, x3, eQ, eR]
  refine ⟨hd, mul_ne_zero (neg_ne_zero.2 (inv_ne_zero r0)) c0, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | exact mul_ne_zero x4 (L.root_ne_zero d1 d2)
  | (clear hd hu
     generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = N at *
     generalize P.pow (env "f" + env "g" * t) (env "m") = X at *
     generalize P.pow (env "c") (env "m" + 1) = K at *
     generalize I.root (1 - (env "c" * t) ^ 2) 2 = s at *
     generalize I.root (env "d") 2 = s1 at *
     field_simp)

theorem rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.heads rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E) (.realWithHeads E) (.realWithHeads E)
    nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.heads rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution.heads], fun E _ => rubi05_01_05Rule036LinearPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialSubstitution_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E) (.complexWithHeads E) (.complexWithHeads E)
    nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
