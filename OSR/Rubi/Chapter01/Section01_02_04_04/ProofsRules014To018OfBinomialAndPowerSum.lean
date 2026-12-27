module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_02_04_04.StatedRules001To018
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.HalfRoot
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.ScaledRootRatio
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.VariesQuadratic

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.x rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.conditions rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.body rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.result
      rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.integrals rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "u0" "u1" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 3) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow .of_linear_substitution (.var rfl) (by decide)) (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var_of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl))
    (by decide) rfl (by simp [DefinedWithPowers]) (by simp [evalWithPowers, show rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.x = "x" from rfl])) (by
    decide))))) (.pow (.app2 _ (.app2 _ (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by
    decide))) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by decide)))) (.app2 _ (.var rfl)
    (.pow .of_linear_substitution (.var_of_eq (hc _ (List.mem_of_getElem? (i := 1) rfl)) (by decide) rfl (by simp
    [DefinedWithPowers]) (by simp [evalWithPowers, show rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution.x = "x" from rfl])) (by decide)))) (.var rfl) (by
    decide))

theorem rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution .real :=
  rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_04_04Rule018LinearPowerTimesBinomialInLinearTimesPowerOfPowerSumInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the monomial factor outside the root wherever the remaining radicand is off its cut. -/
def rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewriting with
  id := "integration.rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "q")))))))]
  description := "Square-root monomial extraction away from the cut of the new radicand" }

def rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `n = 3`, `q = 1`, `r = 5`, `j = 2`, `m = 1/2`, all coefficients `1`, at `x = 1`. -/
theorem rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts.heads rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewritingAwayFromBranchCuts, rubi01_02_04_04Rule014XPowerTimesQuadraticBinomialOverSqrtPolynomialRewriting, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "A" = A, env "B" = B, env "j" = j, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r at hc hF ⊢
  casesm* _ ∧ _
  have hj : j = n + -1 * q := by assumption
  have hr : r = 2 * n + -1 * q := by assumption
  have hq : q = 1 := by assumption
  have hn : n = 3 := by assumption
  subst j r n q
  norm_num at hF ⊢
  have p1 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 1 = x := L.pow.pow_one x
  have p2 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 2 = x ^ 2 := by simpa using L.pow.pow_int x 2
  have p3 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 3 = x ^ 3 := by simpa using L.pow.pow_int x 3
  have p4 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 4 = x ^ 4 := by simpa using L.pow.pow_int x 4
  have p5 (x : ℂ) : (PowerExtension.complexWithHeads E).pow x 5 = x ^ 5 := by simpa using L.pow.pow_int x 5
  simp only [p1, p2, p3, p4, p5] at hF ⊢
  casesm* _ ∧ _
  let W : ℂ → ℂ := fun x => a * x + b * x ^ 3 + c * x ^ 5
  let U : ℂ → ℂ := fun x => a + b * x ^ 2 + c * x ^ 4
  let V : ℂ → ℂ := fun x => P.pow x (2 : ℂ)⁻¹
  have b0 : b ≠ 0 := by assumption
  have hvar : HasNonzeroDerivativeNear t U := by
    refine ((hasNonzeroDerivativeNear_quadratic (b := b) (c := c) (HasNonzeroDerivativeNear.sq t)
      (.of_forall fun x => ((hasDerivAt_id' x).fun_pow 2).differentiableAt) (.inl b0)).const_add a).congr ?_
    intro x
    dsimp [U]
    ring
  have hnear : ∀ᶠ x in 𝓝 t, P.powDefined x 3 := by assumption
  have hnz := hnear.mono fun x h => L.pow.ne_zero x 3 h
  have pD (k : ℤ) : ∀ᶠ x in 𝓝 t, P.powDefined x k := hnz.mono fun x h => L.pow.int_defined x k h
  refine ⟨⟨?_, hvar⟩, fun cut => ?_⟩
  · exact ⟨by simpa using pD 2, by simpa using pD 4⟩
  have hm : m = 1 * (2 : ℂ)⁻¹ ∨ m = -1 * (2 : ℂ)⁻¹ := by assumption
  have hmNear : ∀ᶠ x in 𝓝 t, P.powDefined x m := by assumption
  have hhalf : ∀ᶠ x in 𝓝 t, P.powDefined x (2 : ℂ)⁻¹ := hmNear.mono fun x hd => by
    rcases hm with hm | hm
    · simpa only [hm, one_mul] using hd
    · have ht := L.pow.shift_defined x m 1 hd
      have he : m + ((1 : ℤ) : ℂ) = (2 : ℂ)⁻¹ := by rw [hm]; norm_num
      rwa [he] at ht
  have hV : ContinuousAt V t := (L.pow.deriv _ _ hhalf.self_of_nhds).continuousAt.comp continuousAt_id
  have hVsq : ∀ᶠ x in 𝓝 t, V x ^ 2 = x := hhalf.mono fun x hx => by
    have he := (L.alg.add x (2⁻¹) (2⁻¹) hx hx).2
    rw [show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by norm_num, L.pow.pow_one, ← pow_two] at he
    exact he.symm
  have eWV : ∀ᶠ x in 𝓝 t, W x = V x ^ 2 * U x := hVsq.mono fun x hx => by rw [hx]; dsimp [W, U]; ring
  have hU : I.rootDefined (U t) 2 := rootDefined_complex_of_mem_slitPlane E cut
  have ed : ∀ᶠ x in 𝓝 t, I.rootDefined (W x) 2 := by assumption
  have er : ∀ᶠ x in 𝓝 t, I.root (W x) 2 ≠ 0 := by assumption
  have hW := ed.self_of_nhds
  have wR := er.self_of_nhds
  have w0 := (L.radicand_ne_zero_of_root_ne_zero ⟨hW, wR⟩).2
  have uR := (L.root_sq_eq_and_root_ne_zero ⟨hU, Complex.slitPlane_ne_zero cut⟩).2.2.2
  have v0 : V t ≠ 0 := fun h => w0 (by rw [eWV.self_of_nhds, h, zero_pow two_ne_zero, zero_mul])
  have hu : DifferentiableAt ℂ U t := by dsimp [U]; fun_prop
  have hw : DifferentiableAt ℂ W t := by dsimp [W]; fun_prop
  have hd := L.hasDerivAt_mul_root_div_root_of_eventually_sq_mul hu.hasDerivAt hw.hasDerivAt hV hU hW w0 eWV
  have nt := hnz.self_of_nhds
  have d1 : P.powDefined t 1 := by simpa using L.pow.int_defined t 1 nt
  have d2 : P.powDefined t 2 := by simpa using L.pow.int_defined t 2 nt
  have d3 : P.powDefined t 3 := hnear.self_of_nhds
  have d4 : P.powDefined t 4 := by simpa using L.pow.int_defined t 4 nt
  have d5 : P.powDefined t 5 := by simpa using L.pow.int_defined t 5 nt
  have dV : P.powDefined t (1 / 2) := by simpa only [one_div] using hhalf.self_of_nhds
  have hM : P.powDefined t (m + -(1 / 2)) := by
    rcases hm with hm | hm
    · rw [hm]; norm_num
      simpa using L.pow.int_defined t 0 nt
    · rw [hm]; norm_num
      simpa using L.pow.int_defined t (-1) nt
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 2
  · simpa only [W, U, V, P, pow_one, one_div] using hd
  rotate_right 1
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or, mul_inv, one_mul] at *
  all_goals try casesm* _ ∧ _
  all_goals try (solve | repeat' first | assumption | trivial | apply And.intro)
  generalize I.root (U t) 2 = S at uR ⊢
  generalize I.root (W t) 2 = T at wR ⊢
  generalize V t = X at v0 ⊢
  field_simp
  rw [show (2 * m + -1) / 2 = m + -(1 / 2) by ring, ← (L.alg.add t _ _ dV hM).2,
    show (1 : ℂ) / 2 + (m + -(1 / 2)) = m by ring]
  ring

end

end OSR.Rubi
