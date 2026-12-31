module

public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules037To038
public import OSR.Toolkit.WrittenQuarticEllipticWitness
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticArc
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs (core v2 layout, docs/core-v2.md)

Results in elliptic integrals, over ℝ: the derivative of the amplitude times the integrand of the
elliptic integral, with the algebraic factors of the result locally constant. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The written elliptic primitive also applies at a double root. -/
def rubi01_02_02_02Rule037XSquaredOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant : CalculusRule := { rubi01_02_02_02Rule037XSquaredOverSqrtQuarticTrinomialClosedForm with
  id := "integration.rubi01_02_02_02Rule037XSquaredOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:31"
  conditions := [.ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "a") (.int (-1)))) (.int 0)] }

noncomputable def rubi01_02_02_02Rule037XSquaredOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant.heads : List HeadSemantics := rubi01_02_02_02Rule037XSquaredOverSqrtQuarticTrinomialClosedForm.heads


theorem rubi01_02_02_02Rule037XSquaredOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule037XSquaredOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant.heads rubi01_02_02_02Rule037XSquaredOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp [rubi01_02_02_02Rule037XSquaredOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant, rubi01_02_02_02Rule037XSquaredOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hd, a0, c0, -, hs0⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  have pA := h.self_of_nhds
  have hDisc : 4 * a * c ≤ b ^ 2 := by rcases hd with hd | hd <;> linarith
  have hr2 := Real.sq_sqrt (show 0 ≤ b ^ 2 + -(4 * a * c) by linarith)
  have hr := Real.sqrt_nonneg (b ^ 2 + -(4 * a * c))
  generalize √(b ^ 2 + -(4 * a * c)) = r at *
  obtain ⟨p, hp⟩ : ∃ p, b + r = 2 * a * p := ⟨(b + r) / (2 * a), by field_simp⟩
  obtain ⟨n, hn⟩ : ∃ n, b + -r = 2 * a * n := ⟨(b + -r) / (2 * a), by field_simp⟩
  have hrn : r = a * (p - n) := by linear_combination (hp - hn) / 2
  have hb : b = a * (p + n) := by linear_combination (hp + hn) / 2
  have hc : c = a * (p * n) := by
    have : 4 * a * (c - a * (p * n)) = 0 := by rw [hrn, hb] at hr2; linear_combination hr2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by simp [a0])
    · linarith
  have eA : ∀ v, A v = a * ((1 + n * v ^ 2) * (1 + p * v ^ 2)) := fun v => by
    rw [← hA, hb, hc]; ring
  have hs : 0 < p := by
    have : (b + r) * a⁻¹ = 2 * p := by rw [hp]; field_simp
    rw [this] at hs0; linarith
  have ha : 0 < a := by
    by_contra h0
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 h0) a0
    have h1 : 0 < n := by nlinarith
    have h2 : 0 < (1 + n * t ^ 2) * (1 + p * t ^ 2) := by positivity
    have := eA t; nlinarith
  have hN : ∀ v, 0 < A v → 0 < 1 + n * v ^ 2 := fun v hv => by
    rw [eA] at hv
    have h1 : 0 < 1 + p * v ^ 2 := by positivity
    have := pos_of_mul_pos_right hv ha.le
    first
      | exact pos_of_mul_pos_left this h1.le
      | exact pos_of_mul_pos_right this h1.le
  have e1 : (2 * a * p) * (a⁻¹ * 2⁻¹) = p := by field_simp
  have e2 : 2 * r * (2 * a * p)⁻¹ = 1 - n * p⁻¹ := by
    rw [hrn]; field_simp
  have e3 : ∀ v, 2 * a + 2 * a * n * v ^ 2 = 2 * a * (1 + n * v ^ 2) := fun v => by ring
  have e4 : ∀ v, 2 * a + 2 * a * p * v ^ 2 = 2 * a * (1 + p * v ^ 2) := fun v => by ring
  simp only [hp, hn, e1, e2, e3, e4] at *
  have hq2 := Real.sq_sqrt hs.le
  have hq := Real.sqrt_pos.2 hs
  have e5 : ∀ v, 1 + (1 - (1 - n * p⁻¹)) * (√p * v) ^ 2 = 1 + n * v ^ 2 := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have e6 : ∀ v, 1 + (√p * v) ^ 2 = 1 + p * v ^ 2 := fun v => by rw [mul_pow, hq2]
  have hP : ∀ v, 0 < 1 + p * v ^ 2 := fun v => by positivity
  have h' : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < 1 + n * v ^ 2 := h.mono fun v hv => ⟨hv, hN v hv⟩
  have dq : HasDerivAt (fun v => √p * v) √p t := by simpa using (hasDerivAt_id t).const_mul √p
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (Real.arctan (√p * v)) (1 - n * p⁻¹) :=
    h.mono fun v hv => realEllipticDomain_arctan (by rw [e5]; exact hN v hv)
  have ho : n ≠ 0 := fun h => c0 (by rw [hc, h]; ring)
  have f1 : ∀ v, 2 * a * p + 2 * c * v ^ 2 = 2 * a * p * (1 + n * v ^ 2) := fun v => by
    rw [hc]; ring
  simp only [f1]
  have hdE := hdm.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  refine ⟨by ell_dom h', ?_⟩
  have dN : HasDerivAt (fun v => 1 + n * v ^ 2) (2 * n * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul n).const_add 1).congr_deriv (by simp; ring)
  have dP : HasDerivAt (fun v => 1 + p * v ^ 2) (2 * p * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul p).const_add 1).congr_deriv (by simp; ring)
  have pN := hN t pA
  have pP := hP t
  refine ((((((hasDerivAt_id' t).fun_mul (dN.sqrt pN.ne')).fun_mul
      ((dP.sqrt pP.ne').fun_inv (Real.sqrt_pos.2 pP).ne')).mul_const (√a * n)⁻¹).fun_add
    ((hasDerivAt_ellipticE_arctan_real (w := fun v => √p * v) (by rw [e5]; exact pN) dq).const_mul
    (-(√a * √p * n)⁻¹))).congr_of_eventuallyEq (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have h1 := hN v hv
    have h2 := hP v
    have q1 := Real.sq_sqrt ha.le
    have q2 := Real.sq_sqrt h2.le
    have q3 := Real.sq_sqrt h1.le
    rw [show 2 * a * (1 + n * v ^ 2) * (2 * a * (1 + p * v ^ 2))⁻¹ =
      (1 + n * v ^ 2) / (1 + p * v ^ 2) by field_simp, Real.sqrt_div h1.le, eA,
      Real.sqrt_mul ha.le, Real.sqrt_mul h1.le, hc]
    have := Real.sqrt_pos.2 h1
    have := Real.sqrt_pos.2 ha
    have := Real.sqrt_pos.2 h2
    generalize Heads.realEllipticE _ _ = Y
    nth_rw 1 [← q3]
    nth_rw 1 [← q2]
    generalize √(1 + n * v ^ 2) = X at *
    generalize √(1 + p * v ^ 2) = Z at *
    nth_rw 1 [← hq2]
    generalize √p = q at *
    have hZ : √(Z ^ 2) = Z := Real.sqrt_sq this.le
    rw [hZ]
    field_simp
    rw [hq2]
    linear_combination p * Y * q2
  · rw [e5, e6, eA, Real.sqrt_mul ha.le, Real.sqrt_mul (hN t pA).le]
    have q2 := Real.sq_sqrt pP.le
    have q3 := Real.sq_sqrt pN.le
    have := Real.sqrt_pos.2 pP
    have := Real.sqrt_pos.2 pN
    generalize √(1 + n * t ^ 2) = X at *
    generalize √(1 + p * t ^ 2) = Z at *
    field_simp
    rw [q2, q3]; ring


/-- The written elliptic primitive also applies at a double root. -/
def rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant : CalculusRule := { rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormNondegenerate with
  id := "integration.rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:32"
  conditions := [.ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "a") (.int (-1)))) (.int 0),
    .gt (.var "a") (.int 0)] }

noncomputable def rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant.heads : List HeadSemantics := rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormNondegenerate.heads


theorem rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant.heads rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp [rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant, rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hd, a0, c0, ⟨-, hs0⟩, ha⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  have pA := h.self_of_nhds
  have hDisc : 4 * a * c ≤ b ^ 2 := by rcases hd with hd | hd <;> linarith
  have hr2 := Real.sq_sqrt (show 0 ≤ b ^ 2 + -(4 * a * c) by linarith)
  have hr := Real.sqrt_nonneg (b ^ 2 + -(4 * a * c))
  generalize √(b ^ 2 + -(4 * a * c)) = r at *
  obtain ⟨p, hp⟩ : ∃ p, b + r = 2 * a * p := ⟨(b + r) / (2 * a), by field_simp⟩
  obtain ⟨n, hn⟩ : ∃ n, b + -r = 2 * a * n := ⟨(b + -r) / (2 * a), by field_simp⟩
  have hrn : r = a * (p - n) := by linear_combination (hp - hn) / 2
  have hb : b = a * (p + n) := by linear_combination (hp + hn) / 2
  have hc : c = a * (p * n) := by
    have : 4 * a * (c - a * (p * n)) = 0 := by rw [hrn, hb] at hr2; linear_combination hr2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by simp [a0])
    · linarith
  have eA : ∀ v, A v = a * ((1 + n * v ^ 2) * (1 + p * v ^ 2)) := fun v => by
    rw [← hA, hb, hc]; ring
  have hs : 0 < n := by
    have : (b + -r) * a⁻¹ = 2 * n := by rw [hn]; field_simp
    rw [this] at hs0; linarith
  have hN : ∀ v, 0 < A v → 0 < 1 + p * v ^ 2 := fun v hv => by
    rw [eA] at hv
    have h1 : 0 < 1 + n * v ^ 2 := by positivity
    have := pos_of_mul_pos_right hv ha.le
    first
      | exact pos_of_mul_pos_left this h1.le
      | exact pos_of_mul_pos_right this h1.le
  have e1 : (2 * a * n) * (a⁻¹ * 2⁻¹) = n := by field_simp
  have e2 : -(2 * r * (2 * a * n)⁻¹) = 1 - p * n⁻¹ := by
    rw [hrn]; field_simp; ring
  have e3 : ∀ v, 2 * a + 2 * a * p * v ^ 2 = 2 * a * (1 + p * v ^ 2) := fun v => by ring
  have e4 : ∀ v, 2 * a + 2 * a * n * v ^ 2 = 2 * a * (1 + n * v ^ 2) := fun v => by ring
  simp only [hp, hn, e1, e2, e3, e4] at *
  have hq2 := Real.sq_sqrt hs.le
  have hq := Real.sqrt_pos.2 hs
  have e5 : ∀ v, 1 + (1 - (1 - p * n⁻¹)) * (√n * v) ^ 2 = 1 + p * v ^ 2 := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have e6 : ∀ v, 1 + (√n * v) ^ 2 = 1 + n * v ^ 2 := fun v => by rw [mul_pow, hq2]
  have hP : ∀ v, 0 < 1 + n * v ^ 2 := fun v => by positivity
  have h' : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < 1 + p * v ^ 2 := h.mono fun v hv => ⟨hv, hN v hv⟩
  have dq : HasDerivAt (fun v => √n * v) √n t := by simpa using (hasDerivAt_id t).const_mul √n
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (Real.arctan (√n * v)) (1 - p * n⁻¹) :=
    h.mono fun v hv => realEllipticDomain_arctan (by rw [e5]; exact hN v hv)
  have ho : p ≠ 0 := fun h => c0 (by rw [hc, h]; ring)
  have f1 : ∀ v, 2 * a * n + 2 * c * v ^ 2 = 2 * a * n * (1 + p * v ^ 2) := fun v => by
    rw [hc]; ring
  simp only [f1]
  have hdE := hdm.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  refine ⟨by ell_dom h', ?_⟩
  have dN : HasDerivAt (fun v => 1 + p * v ^ 2) (2 * p * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul p).const_add 1).congr_deriv (by simp; ring)
  have dP : HasDerivAt (fun v => 1 + n * v ^ 2) (2 * n * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul n).const_add 1).congr_deriv (by simp; ring)
  have pN := hN t pA
  have pP := hP t
  refine ((((((hasDerivAt_id' t).fun_mul (dN.sqrt pN.ne')).fun_mul
      ((dP.sqrt pP.ne').fun_inv (Real.sqrt_pos.2 pP).ne')).mul_const (√a * p)⁻¹).fun_add
    ((hasDerivAt_ellipticE_arctan_real (w := fun v => √n * v) (by rw [e5]; exact pN) dq).const_mul
    (-(√a * √n * p)⁻¹))).congr_of_eventuallyEq (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have h1 := hN v hv
    have h2 := hP v
    have q1 := Real.sq_sqrt ha.le
    have q2 := Real.sq_sqrt h2.le
    have q3 := Real.sq_sqrt h1.le
    rw [show 2 * a * (1 + p * v ^ 2) * (2 * a * (1 + n * v ^ 2))⁻¹ =
      (1 + p * v ^ 2) / (1 + n * v ^ 2) by field_simp, Real.sqrt_div h1.le, eA,
      Real.sqrt_mul ha.le, Real.sqrt_mul h2.le, hc]
    have := Real.sqrt_pos.2 h1
    have := Real.sqrt_pos.2 ha
    have := Real.sqrt_pos.2 h2
    generalize Heads.realEllipticE _ _ = Y
    nth_rw 1 [← q3]
    nth_rw 1 [← q2]
    generalize √(1 + p * v ^ 2) = X at *
    generalize √(1 + n * v ^ 2) = Z at *
    nth_rw 1 [← hq2]
    generalize √n = q at *
    have hZ : √(Z ^ 2) = Z := Real.sqrt_sq this.le
    rw [hZ]
    field_simp
    rw [hq2]
    linear_combination n * Y * q2
  · rw [e5, e6, eA, Real.sqrt_mul ha.le, Real.sqrt_mul (hP t).le]
    have q2 := Real.sq_sqrt pP.le
    have q3 := Real.sq_sqrt pN.le
    have := Real.sqrt_pos.2 pP
    have := Real.sqrt_pos.2 pN
    generalize √(1 + p * t ^ 2) = X at *
    generalize √(1 + n * t ^ 2) = Z at *
    field_simp
    rw [q2, q3]; ring


end

section WrittenEllipticRadicand

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit.WrittenQuarticEllipticWitness
open scoped OSR.Toolkit.WrittenQuarticEllipticWitness

/-- The written selectors without extra signs of the quartic coefficients. -/
def rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedForm.id ++ "AsPrinted"
    conditions := tangentTests
    offCutReal := []
    offCutComplex := [] }

noncomputable def rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAsPrinted.heads : List HeadSemantics :=
  rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedForm.heads

/-- At `(a,b,c,x)=(-1,0,1,2)` the source quartic is positive, but the
written ratio under the square root is negative. -/
theorem rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAsPrinted) rfl (tangentEnv : String → ℝ) 2 ?_ ?_ ?_ (h.2 E hE)
  · read_written_quartic_real [rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedForm]
  · filter_upwards [real_positive_near (-1) 0 1 2 (by norm_num)] with t ht
    try simp only [neg_mul, one_mul, zero_mul, add_zero] at ht
    read_written_quartic_real [rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedForm, ht, ht.ne', ht.le, (Real.sqrt_pos.2 ht).ne']
  · have h4 : Real.sqrt (4 : ℝ) = 2 := by
      convert Real.sqrt_sq (show 0 ≤ (2 : ℝ) by norm_num) using 1 <;> norm_num
    read_written_quartic_real [rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedFormAsPrinted, rubi01_02_02_02Rule038XSquaredOverSqrtQuarticTrinomialClosedForm, h4]

end WrittenEllipticRadicand

end OSR.Rubi
