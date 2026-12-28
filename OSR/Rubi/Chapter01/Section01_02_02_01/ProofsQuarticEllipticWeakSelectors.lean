module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules014To041
public import OSR.Toolkit.SlitRoots
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticReal

@[expose] public section
noncomputable section

/-! # Quartic elliptic formulas at zero coefficients and repeated roots -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The printed elliptic formula only needs the stationary scales and the stated root chart. -/
def rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant : CalculusRule := { rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm with
  id := "integration.rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:12"
  conditions := [.ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .gt (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.var "a") (.int (-1)))) (.int 0)] }

noncomputable def rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant.heads : List HeadSemantics := rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm.heads

theorem rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant.heads rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp [rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedFormAtNonnegativeDiscriminant, rubi01_02_02_01Rule037OneOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvF, hdF, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hd, a0, -, hs0⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  have pA := h.self_of_nhds
  have hD : 0 ≤ b ^ 2 + -(4 * a * c) := by
    rcases hd with hd | hd <;> linarith
  have hr2 := Real.sq_sqrt hD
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
    have hpn : p ≤ n := by
      by_contra hn
      have := mul_neg_of_neg_of_pos ha (sub_pos.mpr (lt_of_not_ge hn))
      linarith
    have h1 : 0 < n := hs.trans_le hpn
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
  refine ⟨by ell_dom h', ?_⟩
  refine (((hasDerivAt_ellipticF_arctan_real (w := fun v => √p * v) (by rw [e5]; exact hN t pA) dq).const_mul
    ((√a)⁻¹ * (√p)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have h1 := hN v hv
    have h2 := hP v
    have q1 := Real.sq_sqrt ha.le
    have q2 := Real.sq_sqrt h2.le
    rw [show 2 * a * (1 + n * v ^ 2) * (2 * a * (1 + p * v ^ 2))⁻¹ =
      (1 + n * v ^ 2) / (1 + p * v ^ 2) by field_simp, Real.sqrt_div h1.le, eA,
      Real.sqrt_mul ha.le, Real.sqrt_mul h1.le]
    have := Real.sqrt_pos.2 h1
    have := Real.sqrt_pos.2 h2
    have := Real.sqrt_pos.2 ha
    generalize Heads.realEllipticF _ _ = Y
    generalize √(1 + n * v ^ 2) = X at *
    generalize √a = s at *
    field_simp
    rw [q2]
  · rw [e5, e6, eA, Real.sqrt_mul ha.le, Real.sqrt_mul (hN t pA).le]
    have := Real.sqrt_pos.2 (hP t)
    have := Real.sqrt_pos.2 (hN t pA)
    field_simp

/-- The printed elliptic formula only needs the stationary scales and the stated root chart. -/
def rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtNonnegativeDiscriminant : CalculusRule := { rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormNondegenerate with
  id := "integration.rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtNonnegativeDiscriminant"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:13"
  conditions := [.ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .gt (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "a") (.int (-1)))) (.int 0),
    .gt (.var "a") (.int 0)] }

noncomputable def rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtNonnegativeDiscriminant.heads : List HeadSemantics := rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormNondegenerate.heads

theorem rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtNonnegativeDiscriminant_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtNonnegativeDiscriminant.heads rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtNonnegativeDiscriminant .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp [rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtNonnegativeDiscriminant, rubi01_02_02_01Rule038OneOverSqrtQuarticTrinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvF, hdF, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hd, a0, ⟨-, hs0⟩, ha⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  have pA := h.self_of_nhds
  have hD : 0 ≤ b ^ 2 + -(4 * a * c) := by
    rcases hd with hd | hd <;> linarith
  have hr2 := Real.sq_sqrt hD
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
  refine ⟨by ell_dom h', ?_⟩
  refine (((hasDerivAt_ellipticF_arctan_real (w := fun v => √n * v) (by rw [e5]; exact hN t pA) dq).const_mul
    ((√a)⁻¹ * (√n)⁻¹)).congr_of_eventuallyEq (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have h1 := hN v hv
    have h2 := hP v
    have q1 := Real.sq_sqrt ha.le
    have q2 := Real.sq_sqrt h2.le
    rw [show 2 * a * (1 + p * v ^ 2) * (2 * a * (1 + n * v ^ 2))⁻¹ =
      (1 + p * v ^ 2) / (1 + n * v ^ 2) by field_simp, Real.sqrt_div h1.le, eA,
      Real.sqrt_mul ha.le, Real.sqrt_mul h2.le]
    have := Real.sqrt_pos.2 h1
    have := Real.sqrt_pos.2 h2
    have := Real.sqrt_pos.2 ha
    generalize Heads.realEllipticF _ _ = Y
    generalize √(1 + p * v ^ 2) = X at *
    generalize √a = s at *
    field_simp
    rw [q2]
  · rw [e5, e6, eA, Real.sqrt_mul ha.le, Real.sqrt_mul (hP t).le]
    have := Real.sqrt_pos.2 (hP t)
    have := Real.sqrt_pos.2 (hN t pA)
    field_simp

/-- The printed elliptic formula only needs the stationary scales and the stated root chart. -/
def rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales : CalculusRule := { rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerate with
  id := "integration.rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:16"
  conditions := [.gt (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .or (.gt (.int 0) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0))] }

noncomputable def rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales.heads : List HeadSemantics := rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerate.heads

theorem rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales.heads rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales .real := by
  refine ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hvF : ∀ φ m, E.head ⟨"rubi1", "EllipticF"⟩ [φ, m] = Heads.realEllipticF φ m :=
    (EllipticFHeadHasItsMeaning.real hE).val
  have hdF : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticF"⟩ [φ, m] ↔ Heads.RealEllipticDomain φ m :=
    (EllipticFHeadHasItsMeaning.real hE).dom
  simp [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales, rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvF, hdF, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨⟨-, hba⟩, a0, c0, hdb⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  have pA := h.self_of_nhds
  have ha : 0 < a := by
    by_contra hn
    have ha : a < 0 := lt_of_le_of_ne (not_lt.1 hn) a0
    have hc : c < 0 := by
      have := mul_neg_of_pos_of_neg hba ha
      rwa [inv_mul_cancel_right₀ a0] at this
    have hAt := hA t
    rcases hdb with h | ⟨-, h⟩
    · nlinarith [sq_nonneg (2 * a + b * t ^ 2), mul_nonneg (sq_nonneg t) (sq_nonneg t),
        mul_pos_of_neg_of_neg ha (show a < 0 from ha), mul_neg_of_neg_of_pos ha pA,
        mul_nonneg (show 0 ≤ 4 * a * c - b ^ 2 by linarith) (sq_nonneg (t ^ 2))]
    · have hb : b < 0 := by
        have := mul_neg_of_pos_of_neg h ha
        rwa [inv_mul_cancel_right₀ a0] at this
      have := mul_nonneg_of_nonpos_of_nonpos hb.le (neg_nonpos.2 (sq_nonneg t))
      have := mul_nonneg_of_nonpos_of_nonpos hc.le (neg_nonpos.2 (sq_nonneg (t ^ 2)))
      nlinarith
  obtain ⟨hqd, q, hq, hq4, hqe⟩ := exists_pow_one_fourth_eq_real (E := E) hba
  simp only [hqe] at *
  obtain ⟨hm, e⟩ := quartic_eq_legendre_form_and_elliptic_parameter_lt_one (b := b) hq4 hq ha (by
    rcases hdb with h | ⟨-, h⟩
    · left; linarith
    · right
      have := mul_pos h ha
      rwa [inv_mul_cancel_right₀ a0] at this)
  replace e : ∀ v, A v = _ := fun v => (hA v).symm.trans (e v)
  have hs := h.mono fun v hv => (sqrt_quartic_mul_inv_one_add_sq_sq (q := q) ha hv).1
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (2 * Real.arctan (q * v))
      (2⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹))) :=
    .of_forall fun v => Heads.realEllipticDomain_of_lt_one hm _
  refine ⟨by ell_dom h, ?_⟩
  refine (((hasDerivAt_ellipticF_two_mul_arctan ha pA hm (e t)).const_mul (2 * q * √a)⁻¹).congr_of_eventuallyEq
    (h.mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [(sqrt_quartic_mul_inv_one_add_sq_sq ha hv).2]
    have := Real.sqrt_pos.2 hv
    field_simp
  · field_simp

/-- The printed elliptic formula only needs the stationary scales and the stated root chart. -/
def rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales : CalculusRule := { rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerate with
  id := "integration.rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p:15"
  conditions := [.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "a") (.int (-1)))),
    .gt (.var "a") (.int 0),
    .gt (.int 0) (.var "c")] }

noncomputable def rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales.heads : List HeadSemantics := rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerate.heads

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales_holds_of_laws [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (R : EllipticRadicandLaws I P)
    (C : EllipticIntegralDerivativeLaws I F E DF DE) (S : PositivityLaws I) (T : BranchCutPointLaws I) (rd : EllipticFHeadHasItsMeaning I F DF) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales.conditions rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales.body
      rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales.result := by
  intro env hcs t hF
  have pow4 : ∀ x, P.pow x 4 = x ^ 4 := fun x => by
    have := K.pow_int x 4
    push_cast at this
    exact this.trans (by norm_cast)
  simp [rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales, rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom,
      K.pow_neg_one, K.pow_two, pow4]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hd, a0, c0, ⟨-, hs⟩, ha, hc⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨n, p, hn, hp, e1, e2, e3, e4, eA⟩ := T.exists_quartic_factorization R S hd hs ha hc
  have hD := (R.pos _ hd).1
  have n0 := (R.pos _ hn).2
  have p0 := (R.pos _ hp).2
  have h : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (1 - n * v ^ 2) ∧ SquareRootDefinedAndNonzero I (1 + p * v ^ 2) ∧
      I.root (a + b * v ^ 2 + c * v ^ 4) 2 =
        I.root a 2 * (I.root (1 - n * v ^ 2) 2 * I.root (1 + p * v ^ 2) 2) := by
    filter_upwards [h1, h2] with v g1 g2
    obtain ⟨g3, g4⟩ := SquareRootDefinedAndNonzero.of_pos_mul R ha (eA v)
      (.of_root_ne_zero R g1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using g2)))
    obtain ⟨g5, g6, g7⟩ := T.mul n p _ hn hp g3
    exact ⟨g5, g6, by rw [g4, g7]⟩
  generalize I.root (b ^ 2 + -(4 * a * c)) 2 = r at *
  have e5 : 2 * a * n * (a⁻¹ * 2⁻¹) = n := by field_simp
  have e6 : ∀ v, 1 + -(2 * a * n) * v ^ 2 * (a⁻¹ * 2⁻¹) = 1 - n * v ^ 2 := fun v => by
    field_simp; ring
  have e7 : ∀ v, 1 + 2 * a * p * v ^ 2 * (a⁻¹ * 2⁻¹) = 1 + p * v ^ 2 := fun v => by field_simp
  have e8 : 2 * a * n ≠ 0 := by simp [a0, n0]
  simp only [e1, e2, e3, e5, e6, e7]
  have hq := R.sq _ (R.pos _ hn).1
  have k1 := (SquareRootDefinedAndNonzero.of_pos R hn).ne R
  have k2 := (SquareRootDefinedAndNonzero.of_pos R ha).ne R
  have w1 : ∀ v, 1 - (I.root n 2 * v) ^ 2 = 1 - n * v ^ 2 := fun v => by rw [mul_pow, hq]
  have w2 : ∀ v, 1 - 2 * a * p * (-(2 * a * n))⁻¹ * (I.root n 2 * v) ^ 2 = 1 + p * v ^ 2 := fun v =>
      by
    rw [mul_pow, hq]; field_simp; ring
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticF_of_arcsin (w := fun v => I.root n 2 * v) (t := t)
    (m := 2 * a * p * (-(2 * a * n))⁻¹) (h.mono fun v hv => by rw [w1]; exact hv.1)
    (h.mono fun v hv => by rw [w2]; exact hv.2.1)
    ((hasDerivAt_id' t).const_mul (I.root n 2))
  rw [w1, w2] at g3
  obtain ⟨o1, o2, o3⟩ := h.self_of_nhds
  have m1 := o1.ne R
  have m2 := o2.ne R
  have h1' := h.mono fun v hv => hv.1.1
  have h2' := h.mono fun v hv => hv.2.1.1
  have hn1 := (R.pos _ hn).1
  have h3 : ∀ᶠ v in 𝓝 t, I.root (a + b * v ^ 2 + c * v ^ 4) 2 ≠ 0 := h.mono fun v hv => by
    rw [hv.2.2]; exact mul_ne_zero k2 (mul_ne_zero (hv.1.ne R) (hv.2.1.ne R))
  refine ⟨⟨⟨⟨⟨⟨hD, .inl a0⟩, h1'⟩, ⟨hD, .inl a0⟩, h2'⟩, ⟨⟨⟨hD, .inl a0⟩, hn1⟩, h1⟩,
    h3.mono fun v hv => .inl ⟨k1, hv⟩⟩, ⟨⟨⟨⟨hD, .inl a0⟩, hn1⟩, g1⟩, hD, .inl (neg_ne_zero.2 e8)⟩,
      g2⟩,
    ((g3.const_mul ((I.root a 2)⁻¹ * (I.root n 2)⁻¹)).congr_of_eventuallyEq
      (h.mono fun v hv => ?_)).congr_deriv ?_⟩
  · have := hv.1.ne R
    have := hv.2.1.ne R
    dsimp only
    rw [hv.2.2]
    generalize I.root (1 - n * v ^ 2) 2 = X at *
    generalize I.root (1 + p * v ^ 2) 2 = Y at *
    field_simp
  · rw [o3]; field_simp

/-- RUBI 1.2.2.1 #15 for `a > 0` and `c < 0`, over ℂ. -/
theorem rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales.heads
    rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales .complex :=
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E)
    (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E) (PositivityLaws.complex E) (BranchCutPointLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE)⟩

end

theorem rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales_holds_complex :
    rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    []
    rubi01_02_02_01Rule040OneOverSqrtQuarticTrinomialClosedFormNondegenerateAtWrittenRootScales_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi
